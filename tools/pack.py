#!/usr/bin/env python3
"""Create a deterministic, source-only distribution. Run verify.py first."""
from hashlib import sha256
from io import BytesIO
import gzip
import re
import tarfile

from verify import ROOT, require, theorem_guide, verify_index, verify_sources

def sources():
    paths = ['.github/workflows/verify.yml', '.gitignore', 'CITATION.cff', 'LICENSE',
             'README.md', 'THEOREMS.md', 'ILLUSTRATIONS.md', 'lean-toolchain', 'lake-manifest.json',
             'lakefile.toml', 'ConditionalKernelsPaper.lean', 'statements.json',
             'tools/verify.py', 'tools/Trace.lean.in', 'tools/pack.py']
    for folder in ['ConditionalKernelsPaper', 'Library']:
        paths.extend(p.relative_to(ROOT).as_posix()
                     for p in (ROOT/folder).rglob('*.lean'))
    for name in sorted(paths):
        path = ROOT/name
        require(not path.is_symlink() and path.resolve() == path, 'Symlink in source tree ' + name)
        yield name, path.read_bytes()

def main():
    verify_index()
    verify_sources()
    require(theorem_guide() == (ROOT/'THEOREMS.md').read_text(), 'Stale theorem links')
    version = re.search(r'^version = "([0-9.]+)"$', (ROOT/'lakefile.toml').read_text(), re.M)[1]
    require(f'version: "{version}"' in (ROOT/'CITATION.cff').read_text(), 'Citation version mismatch')
    stem = 'conditional-kernels-paper-' + version
    out = ROOT/'dist'
    out.mkdir(exist_ok=True)
    archive = out/(stem+'.tar.gz')
    with archive.open('wb') as dest, gzip.GzipFile(filename='', mode='wb', fileobj=dest, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode='w|', format=tarfile.PAX_FORMAT) as tar:
            for name, data in sources():
                info = tarfile.TarInfo(stem + '/' + name)
                info.size = len(data)
                info.mode = 0o644
                info.mtime = 0
                tar.addfile(info, BytesIO(data))
    digest = sha256(archive.read_bytes()).hexdigest()
    (out/(archive.name+'.sha256')).write_text(f'{digest}  {archive.name}\n')
    print(f'{digest}  {archive.name}')

if __name__ == '__main__':
    main()
