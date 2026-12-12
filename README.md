# Spectral-gap undecidability does not require fine-tuning

Seth Douglas and Nidhal Mghirbi. Preprint, version 6.0.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24853342) (all versions). Version 6.0.0 [DOI 10.5281/zenodo.25118381](https://doi.org/10.5281/zenodo.25118381).

*Robustness to shared and local perturbations, with and without boundaries*

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Citation metadata](CITATION.cff)

## Abstract

Can small errors in a local interaction make the spectral gap decidable? We construct computable families for which no algorithm separates the gapped and strongly gapless inputs, even if the algorithm is tailored to the particular error. Fix the error across inputs and sample sizes. On open cubes grown from a fixed corner, arbitrary Hermitian errors may vary between $3\times3\times3$ blocks. Their supremum norm may be any value below $2^{-64}$ times the supremum of the local interaction norms. No corrections are needed. On rings we allow one Hermitian two-site error of norm below $1/8$ on every bond, with both promises tested at all sufficiently large lengths. Both results include noncomputable errors. For a different open-cube family, a spatially uniform shift admits a relative radius of at least one. For our open-chain and open-square families, a separator within the respective uniform-error balls would imply that the shift computes the halting set. If a uniform error may change with size, every bounded computable family on fixed blocks admits arbitrarily small such errors yielding a computable separator.

**Keywords** — spectral gap, computable inseparability, disorder, spin chains, periodic boundaries

## About this version

Preprint. Version 6.0.0. The text is licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0. The 14-page overview compares the geometries, error bounds and proof methods. Theorem I gives a relative radius of at least 2^-64 for arbitrary Hermitian site disorder on corner-fixed open three-dimensional cubes, with J ≤ 452000. Each 3×3×3 block keeps its error across inputs and sizes. Theorem J covers rings without boundaries under every translation-invariant Hermitian two-site error of norm below 1/8, including noncomputable errors. Corollary 43.1 extends the same enumeration to the open unit ball. For the open-cube conclusion of Theorem A, Corollary 26.2 gives relative radii of at least 1/4 at fixed scale and one when the scale is indexed. Proposition 27.4 explains why the field must be shared across sizes. Allowing even a spatially uniform shift to change with size admits arbitrarily small computable shifts that permit a separator for any bounded uniformly computable family on fixed blocks. A new 152-target Lean core checks the conditional readout of I and reduction of J. The revision corrects the contraction estimate and notation in H, clarifies the chain iteration and establishes computability of the planar interpreter bound. It makes the separator, strict supremum and family quantifiers explicit and clarifies the classical conclusions, site dimensions, convergence and form estimates. In J it specifies how to clear and restore a neighboring request, charge paths to global edges, reserve the suffix after acquisition, start the weighted bound at twice A for one fixed line interaction and enforce coordinate agreement on every traversed arm. The previous version is 5.0.0 (10.5281/zenodo.25106124).

## Results and scope

- **Theorem A** gives a computable family on open cubes that tolerates every sufficiently small common Hermitian shift of the same range, including shifts with noncomputable coefficients.
- **Theorem B** gives a fixed interaction on open squares with a gapless edge band under every sufficiently small common Hermitian shift of its range.
- **Theorem D** gives a gapped impurity on eligible anchored cubes whose corner readout settles with no computable bound.
- **Theorems F and G** give analogous undecidable gap problems on open squares and open chains under common computable shifts. Corollary 2.2 extends the result to every shift outside the halting upper cone in the respective balls.
- **Theorem H** allows one shared small site-dependent field on side-65 blocks of cubes grown from a fixed corner. Each block retains its error across family indices and cube sizes.
- **Theorem I** allows arbitrary shared site disorder on side-three blocks, with field supremum strictly below 452000 × 2^-64. The construction needs no counterterms.
- **Theorem J** uses the same two-site shift on every bond for every index and length. Both promises cover all sufficiently large circumferences.
- **Strict-boundary and zero-temperature corollaries** answer the questions on planar aperiodic systems and ground-state stability listed on page 16.

A companion paper treats small iid Hermitian disorder on cubes. [Companion preprint](https://doi.org/10.5281/zenodo.25026451)

## Formal verification

The archive includes the manuscript, its LaTeX sources, programs, tables and five Lean 4 cores with audit receipts. Appendix A identifies the checked implications and the physical and analytic assumptions they use.

From each Lean directory, run `lake exe cache get` and `lake build` with its pinned toolchain.

- [Cubic logic core](paper/anc/lean/README.md) · [Audit receipt](paper/anc/lean/RECEIPT.md)
- [Planar reduction](paper/anc/planar-lean/README.md) · [Audit receipt](paper/anc/planar-lean/RECEIPT.md)
- [Open-chain core](paper/anc/chain-lean/README.md) · [Audit receipt](paper/anc/chain-lean/RECEIPT.md)
- [Local-field core](paper/anc/local-field-lean/README.md) · [Audit receipt](paper/anc/local-field-lean/RECEIPT.md)
- [Readout of I and reduction of J](paper/anc/additions-lean/README.md) · [Audit receipt](paper/anc/additions-lean/RECEIPT.md) · [Remaining assumptions](paper/anc/additions-lean/STATEMENT-MISMATCHES.md)

## Archive contents and build

The 319-page manuscript, LaTeX source, both abstract forms and the build script are in `paper/`. Run `python -I -B build.py` there with pdfLaTeX available. The script runs three passes in a fresh directory, checks the final log and copies the result to `main.pdf`. Verify the distributed files from the repository root with `sha256sum -c SHA256SUMS`.

## Run the finite checks

Run these commands from the repository root. The planar checks use NumPy. Compare the output with the adjacent `.expected.json` files, allowing for platform line endings.

```sh
python -I -B paper/anc/programs/finite_examples.py
python -I -B paper/anc/planar/boxes_exact.py
python -I -B paper/anc/planar/boxes_raster.py
python -I -B paper/anc/planar/layout_forward.py
python -I -B paper/anc/planar/layout_inverse.py
```

Appendix B documents the additional chain and field programs and their `.run.json` outputs, including the packed chain table and the side-65 local-field table. Appendix B.3 gives the seven finite checks in `paper/anc/radius/` and `paper/anc/rings/`. Run `certify.py` before `verify.py` in a working copy of the radius directory. Each program writes a local JSON report. Appendix A gives the Lean generator and table check commands.

## Version history

- Version 5.0.0 [10.5281/zenodo.25106124](https://doi.org/10.5281/zenodo.25106124)
- Version 4.0.1 [10.5281/zenodo.25077493](https://doi.org/10.5281/zenodo.25077493)
- Version 4.0.0 [10.5281/zenodo.25074458](https://doi.org/10.5281/zenodo.25074458)
- Version 3.0.1 [10.5281/zenodo.24994904](https://doi.org/10.5281/zenodo.24994904)
- Version 3.0.0 [10.5281/zenodo.24989600](https://doi.org/10.5281/zenodo.24989600)
- Version 2.1.0 [10.5281/zenodo.24966532](https://doi.org/10.5281/zenodo.24966532)
- Version 2.0.0 [10.5281/zenodo.24869264](https://doi.org/10.5281/zenodo.24869264)
- Version 1.0.0 [10.5281/zenodo.24853343](https://doi.org/10.5281/zenodo.24853343)

## Assistance and responsibility

Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Sol and GPT-6.2 Astra assisted with this work. The authors take responsibility for every claim. See “How this work was done” in the paper.

## Citation and licence

Douglas, Seth, and Nidhal Mghirbi (2026). *Spectral-gap undecidability does not require fine-tuning*. Version 6.0.0. Zenodo. [Archive DOI](https://doi.org/10.5281/zenodo.24853342)

The paper and documentation are licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
