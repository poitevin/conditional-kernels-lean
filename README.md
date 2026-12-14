# Independence and canonical bases in atomless Nakano lattices

Lean companion to Pedro Poitevin’s paper. This package checks results on conditional distributions, definable closure, nondividing, canonical bases and metric imaginaries in the many-ball language with a named modular. The paper assumes an interval of exponents `[r,s]` with `1 ≤ r ≤ s < ∞`. Several lemmas in Lean work for a general compact range. The diffuse example in Section 9.10 requires `r < s`.

## Reproduce the verification

Install Lean with Elan, Git and Python 3.9 or later. From the package root run

```sh
lake exe cache get
python3 tools/verify.py
```

The first command fetches the Mathlib build cache. The second calls `lake build`, checks the source inventory and the paper index, then runs a Lean dependency audit over the indexed declarations. The first build compiles the research libraries and may take considerable time. No sibling checkout, paper file or Python package is required. A fresh installation needs network access for the toolchain and Git dependencies.

Lean is pinned to [4.29.1](lean-toolchain). The [Lake manifest](lake-manifest.json) records the exact Git revisions, including Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. Keep this manifest when reproducing a release.

To check the TeX digests and label locations, pass the directory containing the paper's `main.tex`. The verifier accepts either the maintained sources or the unpacked arXiv source bundle for this release. Both layouts use the same section files. The arXiv layout also checks the bundled preamble, author file and bibliography.

```sh
python3 tools/verify.py /path/to/conditional_kernels_nondividing
```

To inspect the main result independently after building, run

```sh
printf '%s\n' 'import ConditionalKernelsPaper' \
  '#check ConditionalKernelsPaper.nondividing' \
  '#print axioms ConditionalKernelsPaper.nondividing' | lake env lean --stdin
```

## Read the proofs

[THEOREMS.md](THEOREMS.md) links all 76 numbered items, including definitions and examples, and twelve additional passages to declarations in this checkout. [statements.json](statements.json) records the fully qualified names, owning modules, TeX labels and SHA-256 digests of the paper sources. Some entries combine several results. The guide records a mathematical correspondence. Lean checks the displayed formal statements and their proofs. Matching their hypotheses and conclusions to the prose is a separate reading task.

* [Theorem 1.3](ConditionalKernelsPaper/Nondividing.lean) states the projection and joint conditional law criterion together with uniqueness of the nondividing extension. The proof separates the zero projection and allows every positive nonzero covering anchor in the generated closed sublattice.
* In [Section 2.4](ConditionalKernelsPaper/ReductExample.lean), when $r<s$, two positive unit vectors agree on every quantifier-free formula in the reduct. Doubling them gives different modulars. A [quantified formula](ConditionalKernelsPaper/ReductFormula.lean) separates them in the reduct itself. At constant exponent the [norm power](ConditionalKernelsPaper/ReductBands.lean) defines the modular without quantifiers.
* [Section 3](ConditionalKernelsPaper/RelativeProduct.lean) constructs the relative product on Boolean events. The checks for Proposition 3.3(ii) and Lemma 3.7 use the isomorphism versions of transport. Lemma 5.4 transports the anchored tests directly.
* [Section 4](ConditionalKernelsPaper/ParameterBands.lean) separates closure under countable joins from closure under arbitrary joins. [Example 4.6](ConditionalKernelsPaper/ComponentAlgebra.lean) computes both algebras in components.
* [Theorem 6.4](ConditionalKernelsPaper/Geometry.lean) gives a unique extension by preservation of the band and the law. [Theorems 7.5 and 7.6](ConditionalKernelsPaper/Extension.lean) identify this particular extension through [stationarity](ConditionalKernelsPaper/Stationarity.lean). As in Section 7, smallness of the algebraic base in the imaginary expansion is explicit.
* [The constant-exponent example](ConditionalKernelsPaper/ConstantBernoulli.lean) constructs the two components by splitting events on the support of the anchor. The [type and slice calculations](ConditionalKernelsPaper/ConstantBernoulliSlices.lean) cover Sections 6 and 9, including the value at the median and the join of the slice supports.
* [The weighted Bernoulli example](ILLUSTRATIONS.md) follows the same components through Sections 5–7 and 9. The [product model](ConditionalKernelsPaper/WeightedModel.lean) gives the ordinary and weighted laws. [The final proofs](ConditionalKernelsPaper/WeightedExample.lean) derive the two dividing examples, the three slices at level 3/4, distinct types as the threshold varies, and the common least base.
* The [two-element equality structure](ConditionalKernelsPaper/FiniteEquality.lean) after Theorem 7.5 has two nonforking global extensions of its unique one-type over the empty set. The swap exchanges them.
* [Section 8](ConditionalKernelsPaper/SmallSets.lean) passes to small families. [Section 9](ConditionalKernelsPaper/Slices.lean) treats lattice terms, rational linear forms and identity slices. In [the example of identical slices](ConditionalKernelsPaper/ZeroSlices.lean), Lean finds a nonzero vector disjoint from any small base. Its slices agree with those of zero, but its norm distinguishes the types. The [constant-exponent calculation](ConditionalKernelsPaper/ConstantBases.lean) specializes Propositions 9.8 and 9.9 to prove that the least real definably closed base over a positive element $a$ is either $\{0\}$ or $\mathbb R a$.
* In the moving-threshold example of Section 9, the [fixed elementary submodel](ConditionalKernelsPaper/MovingBase.lean) consists of functions of $(q,x)$. Lean verifies the [jump of the slice map](ConditionalKernelsPaper/MovingSlices.lean) on the unit ball and continuity of the integrated powered quantile. This includes constant exponents.
* At the end of Section 9, [the interval model](ConditionalKernelsPaper/IntervalLp.lean) identifies Mathlib’s real $L^{p_0}([0,1])$ with its Boolean cut model. The [two-generator proof](ConditionalKernelsPaper/TwoGenerators.lean) uses the rational cuts of $t/1$ to show that $1$ and $t$ definably generate this model in every ball sort.
* Section 10 proves [weak elimination of imaginaries](Library/NakanoLattices/MetricImaginaries/WeakElimination.lean) and [failure of full elimination](Library/NakanoLattices/MetricImaginaries/BinaryProductWitness.lean).

`Library/` contains the local source modules needed by this target, copied from the Nakano manuscript and its foundations, the earlier conditional kernels project, and the continuous logic, Banach lattice and axiomatization libraries. The product calculation uses the general indicator lemmas extracted in [IndicatorQuantiles.lean](Library/NakanoLattices/Conditioning/IndicatorQuantiles.lean). [Example 9.10](ConditionalKernelsPaper/Diffuse.lean) includes the general singleton-anchor lemma and the diffuse calculation. The manuscript’s separate three- and four-interval examples are omitted. The files in `ConditionalKernelsPaper/` contain the paper-specific proofs and assemblies. The package has no Lake dependency on the working manuscript or the historical standalone project.

## Scope of the checks

The main theorem is stated for the original Boolean ball model. The parameters record the range, bound on the modular, model, saturation, homogeneity and smallness hypotheses. [The model check](ConditionalKernelsPaper/Model.lean) proves the model assertion of Appendix A.3 directly from the Boolean axioms, semifiniteness, splitting and exponent conditions. The appendix checks the interval axioms and invokes Theorem 11.1 of *Explicit axioms for atomless Nakano lattices* to identify models of the theory in Section 2. Lean checks satisfaction of the axioms, including the additional polynomial containment tests for general compact ranges. The identification with the classical theory is a cited result in the paper. [The comparison with a supplied measure space](ConditionalKernelsPaper/Scalar.lean) takes its mass-preserving quotient map as data.

The bundled libraries include older comparison results. [The build audit](ConditionalKernelsPaper/Audit.lean) traces selected proof dependencies and requires the geometric and stationarity steps in the main theorem. [The index audit](tools/Trace.lean.in) checks every indexed declaration and its owning module, examines the transitive dependencies of its type and proof, and rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`. It rejects the umbrella `Mathlib` import and named Stone, Loomis–Sikorski, representation and conditional expectation dependencies. Eight explicit declarations for the examples and positive-generator criterion may use a standard function-space model. The check lists those names and reports each such use. This test concerns the indexed proofs. It does not remove unused comparison theorems from imported modules or certify a philosophical property by itself.

The [fair-bit calculation](ConditionalKernelsPaper/Joint.lean) uses a product with the required symmetry. The [general slice calculation](ConditionalKernelsPaper/Thresholds.lean) derives the jump from conditional masses on two nested events. The moving-threshold example verifies those identities in the weighted product. The paper cites [Ben Yaacov, Lemma 1.7](https://math.hawaii.edu/home/jla/169-530-1-PB.pdf#page=5) for the fact that each coordinate of a uniform canonical base is uniformly continuous. Lean proves that the slice fails this condition for a single fixed model. The twelve extra passages are listed separately at the end of the guide. The [illustration audit](ILLUSTRATIONS.md) links the unnumbered examples to their proofs and identifies short calculations that have no separate entry.

## Release and citation

[CITATION.cff](CITATION.cff) gives the software citation. [Version 0.1.1](https://github.com/poitevin/conditional-kernels-lean/releases/tag/v0.1.1) matches the revised paper with the shorter abstract and the discussion of Example 9.10 on the first page. The TeX checksums include the updated software citation. All Lean sources, dependency versions and paper labels are unchanged from [version 0.1.0](https://github.com/poitevin/conditional-kernels-lean/releases/tag/v0.1.0). The source archive and checksum can be reproduced locally after verification.

```sh
python3 tools/pack.py
cd dist
shasum -a 256 -c *.sha256
```

The archive excludes `.lake`, local build products and the paper. The [workflow](.github/workflows/verify.yml) runs the package checks on GitHub. After changing a formal statement, review its entry in `statements.json` and regenerate the source links with `python3 -c "from tools.verify import theorem_guide; print(theorem_guide(), end='')" > THEOREMS.md`.

## License

The Lean companion, including the bundled research libraries, is licensed under the [Apache License 2.0](LICENSE). External dependencies retain their own licenses.
