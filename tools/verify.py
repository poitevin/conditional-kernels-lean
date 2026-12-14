#!/usr/bin/env python3
"""Check the release against the Lean environment and, optionally, the paper."""
from pathlib import Path
import hashlib, json, re, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parents[1]

def require(ok, why):
    if not ok:
        raise SystemExit(why)

def verify_index(paper=None):
    data = json.loads((ROOT / 'statements.json').read_text())
    items = data['items']
    expected = [f'{section}.{n}' for section, total in
                zip([*range(1, 11), 'A'], [3, 4, 16, 14, 9, 6, 7, 3, 10, 2, 2])
                for n in range(1, total+1)]
    require([s['number'] for s in items] == expected, 'Incomplete or reordered statement index')
    require(len(set(s['label'] for s in items)) == len(items), 'Repeated paper label')
    if paper:
        files = ['main.tex', 'macros.tex'] + [str(f.relative_to(paper)) for f in (paper/'sections').glob('*.tex')]
        require(set(files) == set(data['sha256']), 'Paper file inventory changed')
        # The preprint has a self-contained main file, local template and compiled references.
        expected_files = data['sha256'].copy()
        if (paper / 'latex' / 'preamble.tex').is_file() or (
            hashlib.sha256((paper / 'main.tex').read_bytes()).hexdigest() ==
            data['arxiv_sha256']['main.tex']
        ):
            expected_files.update(data['arxiv_sha256'])
        for name, digest in expected_files.items():
            f = paper / name
            require(f.is_file(), f'Missing paper source {name}')
            require(hashlib.sha256(f.read_bytes()).hexdigest() == digest, f'Paper source changed at {name}')
    names = {}
    require([row['label'] for row in data['passages']] == [
        'subsec:representations', 'subsec:types', 'eq:finite-cuts', 'eq:modular-splitting',
        'eq:weighted-components', 'subsec:stable-nonforking', 'sec:extensions',
        'sec:canonical-bases',
        'eq:canonical-interdefinability', 'eq:slice-family', 'subsec:exponent-bases',
        'subsec:algebra-models'],
        'Incomplete or reordered list of additional passages')
    for row in items + data['passages']:
        require(row['decls'], 'No Lean declarations for ' + row['label'])
        if paper:
            file, line = row['source'].split('#L')
            require(('label{' + row['label'] + '}') in (paper / file).read_text().splitlines()[int(line)-1],
                    'Wrong paper label for ' + row['label'])
        for entry in row['decls']:
            name, module = entry['name'], entry['module']
            require(names.setdefault(name, module) == module, 'Inconsistent source of '+name)
    return names

def module_path(module):
    src = ROOT if module.split('.')[0] == 'ConditionalKernelsPaper' else ROOT/'Library'
    return src/(module.replace('.', '/')+'.lean')

def theorem_guide():
    """Generate line links from the indexed names and the bundled source."""
    data = json.loads((ROOT/'statements.json').read_text())
    lines = ['# Guide to the Lean proofs', '',
             'Each entry gives the TeX label followed by links to the Lean source. '
             'The index groups definitions, supporting calculations and conclusions. '
             'For the precise hypotheses, follow the links to the declarations.', '']
    section = None
    for row in data['items'] + data['passages']:
        key = row.get('number', 'extra').split('.')[0]
        if key != section:
            lines.extend(['## ' + {'A': 'Appendix A', 'extra': 'Additional passages'}.get(key, 'Section ' + key), ''])
            section = key
        prefix = f"{row['kind']} {row['number']} · " if 'number' in row else ''
        lines.extend([f"### {prefix}{row['title']}", '',
                      f"`{row['label']}` in `{row['source']}`", ''])
        for entry in row['decls']:
            path = module_path(entry['module'])
            text = path.read_text()
            name = entry['name']
            short = name.split('.')[-1]
            decl = re.search(r'^[^\n]*?\b(?:theorem|lemma|def|abbrev|class|structure|inductive|alias) +'
                             r'(?:[\w.]+\.)?' + re.escape(short) + r'(?![\w.])', text, re.M)
            require(decl, 'Cannot find source for ' + name)
            line = text.count('\n', 0, decl.start())+1
            lines.append(f'- [`{short}`]({path.relative_to(ROOT).as_posix()}#L{line} "{name}")')
        lines.append('')
    return '\n'.join(lines)

def verify_sources():
    todo = ['ConditionalKernelsPaper']
    files = set()
    while todo:
        module = todo.pop()
        path = module_path(module)
        if path in files:
            continue
        require(path.is_file() and not path.is_symlink(), 'Missing source '+str(path))
        files.add(path)
        for dep in re.findall(r'^(?:(?:public|meta) )*import +([.\w]+)',path.read_text(),re.M):
            require(dep != 'Mathlib', f'Whole Mathlib in {path}')
            if dep.split('.')[0] in ['Axioms2','ConditionalKernelsNondividing','ConditionalKernelsPaper',
                                   'Nakano','NakanoLattices','NakanoFoundations','GurarijBanachLattice','ContinuousLogic']:
                todo.append(dep)
    all_files = {ROOT / 'ConditionalKernelsPaper.lean'}
    for folder in ['ConditionalKernelsPaper', 'Library']:
        all_files.update((ROOT / folder).rglob('*.lean'))
    require(all_files == files, f'Unreferenced sources: {all_files - files}')
    packages = json.loads((ROOT/'lake-manifest.json').read_text())['packages']
    require(all(p['type']=='git' and re.fullmatch('[a-f0-9]{40}', p['rev']) for p in packages),
            'Dependencies must be pinned git commits')
    print(f'Checked {len(files)} source files and {len(packages)} dependency pins.',flush=True)

def trace(names):
    template = (ROOT/'tools'/'Trace.lean.in').read_text()
    quotes = ',\n'.join(f'    (`{n}, `{m})' for n,m in sorted(names.items()))
    return template.replace('ROWS', quotes)

def verify_checkouts():
    packages = json.loads((ROOT/'lake-manifest.json').read_text())['packages']
    for p in packages:
        dep = ROOT/'.lake'/'packages'/p['name']
        rev = subprocess.check_output(['git','rev-parse','HEAD'], cwd=dep, text=True).strip()
        require(rev == p['rev'], 'Checkout revision differs for ' + p['name'])
        clean = subprocess.run(['git','diff','--quiet','HEAD','--','*.lean','lake-manifest.json',
                                'lean-toolchain','lakefile.toml'], cwd=dep)
        require(clean.returncode == 0, 'Modified dependency sources in ' + p['name'])

def main():
    require(len(sys.argv) <= 2, 'Usage: python3 tools/verify.py [directory of paper sources]')
    names = verify_index(Path(sys.argv[1]).resolve() if len(sys.argv)==2 else None)
    verify_sources()
    subprocess.run(['lake','build'],cwd=ROOT,check=True)
    verify_checkouts()
    with tempfile.TemporaryDirectory() as tmp:
        test = Path(tmp)/'CheckPaper.lean'
        test.write_text(trace(names))
        subprocess.run(['lake','env','lean',str(test)],cwd=ROOT,check=True)
    print(f'Checked 76 numbered items and 12 additional passages with {len(names)} distinct declarations.')

if __name__ == '__main__':
    main()
