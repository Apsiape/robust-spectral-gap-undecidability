# Spectral-gap undecidability does not require fine-tuning

Seth Douglas and Nidhal Mghirbi. Preprint, version 5.0.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24853342) (all versions). Version 5.0.0 [DOI 10.5281/zenodo.25106124](https://doi.org/10.5281/zenodo.25106124).

*Robustness to shared perturbations on open lattices in one, two and three dimensions*

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Citation metadata](CITATION.cff)

## Abstract

Can a small error in a local interaction make the spectral gap decidable? We construct computable families on open chains, squares and cubes for which the answer is no. Given a family index, an algorithm must distinguish two cases. In the first, all sufficiently large samples have a unique ground state and a gap bounded below by a positive constant. In the second, the energy levels fill an interval above the ground energy as the sample grows. No algorithm that halts on every index can separate these cases. Add the same small Hermitian error to every block for all indices and sizes. On chains and squares, an error that allowed a decision algorithm would itself have to encode the halting problem. Almost every error preserves undecidability. On cubes every error in the ball is allowed. A second cubic construction tolerates any Hermitian field below an explicit, extremely small radius. The error can vary among blocks 65 sites wide in each direction. Each block keeps its error across indices and as the cubes grow from a fixed corner. A separator would locate the crossing of two sector energies at zero field by successively halving an interval and continuing the crossing curve to zero. In two restricted classes of chains, one arbitrarily small change makes it possible to decide which inputs are gapped, gapless or neither.

**Keywords** — spectral gap, computable inseparability, robustness, spin chains, aperiodic tilings

## About this version

Preprint. Version 5.0.0. The text is licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0. Theorem G treats open chains under every small common computable Hermitian shift. Corollary 2.2 shows that on chains and squares a shift permitting a computable separator must compute the halting set. Almost every shift in the stated balls preserves undecidability. Proposition 27.3 shows that generic robustness requires a continuum of traceless limiting tables. The chain fragility results give decidability after arbitrarily small changes for two restricted classes, chains with energetically accessible cuts and quadratic fermion chains. Theorem H covers every sufficiently small site-dependent Hermitian field shared across the family and sizes on corner-fixed cubes. The questions table records the answers to Miękisz's 1999, 2025 and 2026 questions on strict boundaries and ground-state stability. Added Lean cores for chains (142 targets) and the local field (154 targets). The previous version is 4.0.1 (10.5281/zenodo.25077493).

## Results and scope

- **Theorem A** gives a computable family on open cubes that tolerates every sufficiently small common Hermitian shift of the same range, including shifts with noncomputable coefficients.
- **Theorem B** gives a fixed interaction on open squares with a gapless edge band under every sufficiently small common Hermitian shift of its range.
- **Theorem D** gives a gapped impurity on eligible anchored cubes whose corner readout settles with no computable bound.
- **Theorems F and G** give analogous undecidable gap problems on open squares and open chains under common computable shifts. Corollary 2.2 extends the result to every shift outside the halting upper cone in the respective balls.
- **Theorem H** allows one shared small site-dependent field on side-65 blocks of cubes grown from a fixed corner. Each block retains its error across family indices and cube sizes.
- **Strict-boundary and zero-temperature corollaries** answer the questions on planar aperiodic systems and ground-state stability listed on page 2.

A companion paper treats small iid Hermitian disorder on cubes. [Companion preprint](https://doi.org/10.5281/zenodo.25026451)

## Formal verification

The archive includes the manuscript, its LaTeX sources, programs, tables and four Lean 4 cores with audit receipts. Appendix A identifies the checked implications and the physical and analytic assumptions they use.

From each Lean directory, run `lake exe cache get` and `lake build` with its pinned toolchain.

- [Cubic logic core](paper/anc/lean/README.md) · [Audit receipt](paper/anc/lean/RECEIPT.md)
- [Planar reduction](paper/anc/planar-lean/README.md) · [Audit receipt](paper/anc/planar-lean/RECEIPT.md)
- [Open-chain core](paper/anc/chain-lean/README.md) · [Audit receipt](paper/anc/chain-lean/RECEIPT.md)
- [Local-field core](paper/anc/local-field-lean/README.md) · [Audit receipt](paper/anc/local-field-lean/RECEIPT.md)

## Archive contents and build

The 214-page manuscript, LaTeX source, both abstract forms and the build script are in `paper/`. Run `python -I -B build.py` there with pdfLaTeX available. The script runs three passes in a fresh directory, checks the final log and copies the result to `main.pdf`. Verify the distributed files from the repository root with `sha256sum -c SHA256SUMS`.

## Run the finite checks

Run these commands from the repository root. The planar checks use NumPy. Compare the output with the adjacent `.expected.json` files, allowing for platform line endings.

```sh
python -I -B paper/anc/programs/finite_examples.py
python -I -B paper/anc/planar/boxes_exact.py
python -I -B paper/anc/planar/boxes_raster.py
python -I -B paper/anc/planar/layout_forward.py
python -I -B paper/anc/planar/layout_inverse.py
```

Appendix B documents the additional chain and field programs and their `.run.json` outputs, including the packed chain table and the side-65 local-field table. Appendix A gives the Lean generator and table check commands.

## Version history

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

Douglas, Seth, and Nidhal Mghirbi (2026). *Spectral-gap undecidability does not require fine-tuning*. Version 5.0.0. Zenodo. [Archive DOI](https://doi.org/10.5281/zenodo.24853342)

The paper and documentation are licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
