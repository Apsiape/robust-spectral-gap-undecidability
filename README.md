# Spectral-gap undecidability is not fine-tuned

Seth Douglas and Nidhal Mghirbi. Preprint, version 4.0.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24853342) (all versions). Version 4.0.0 [DOI 10.5281/zenodo.25074458](https://doi.org/10.5281/zenodo.25074458).

*Robustness to translation-invariant perturbations on open squares and cubes*

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Citation metadata](CITATION.cff)

## Abstract

The spectral gap determines whether low-temperature excitations can cost arbitrarily little energy. Can coupling errors erase spectral-gap undecidability? With open boundaries, it survives any sufficiently small Hermitian shift on the cube stencil, including noncomputable ones. On squares it survives computable 3×3 shifts of operator norm below 1/16, with original table norms below one. The same shift matrix is added at every block and to every family member. For each shift, no algorithm on the family index separates unique ground states with lasting gaps from spectra becoming dense just above the ground energy as samples grow. A companion paper covers small iid disorder on cubes. Pattern counts differ from those in a fault-free square by at most a fixed allowance plus a fixed amount per failed test. The planar verifier answers Miękisz's Open Problem 1 with a uniquely ergodic aperiodic system of finite type with the strict boundary property. Its invariant measure remains the unique translation-invariant ground-state measure at zero temperature under sufficiently small translation-invariant perturbations of any fixed range.

**Keywords** — spectral gap, undecidability, fine-tuning, robustness, translation invariance, domain walls, aperiodic tilings, quantum spin systems, computable inseparability, strict boundary property, ground-state stability, Lean 4, formal verification

## About this version

Preprint. Version 4.0.0. Text: CC BY 4.0. Programs and Lean code: MIT or Apache-2.0. Theorem F extends spectral-gap undecidability to open squares under every common computable Hermitian shift on the 3×3 stencil of operator norm below 1/16. The planar verifier gives the strict boundary property and stability at zero temperature. Theorems A, B and D retain the cubic, edge-band and impurity results. The companion paper covers iid disorder on cubes. Version 4.0.0 corrects three points in v3.0.1 by qualifying the homogeneous-vacuum obstruction for rank-one components, requiring the reference-band projector to have positive rank and a nonempty complement for all sufficiently large sizes, and counting two gauge components on the open cube. Previous version: 3.0.1 (10.5281/zenodo.24994904).

## Results and scope

- **Theorem A** gives a computable family on open cubes. It tolerates every sufficiently small common Hermitian shift of the same range, including shifts with noncomputable coefficients. On three-tori every family member satisfies neither spectral promise.
- **Theorem B** gives a fixed interaction on open squares with a gapless edge band under every sufficiently small common Hermitian shift of its range.
- **Theorem D** encodes an input by the location of one defect. On eligible anchored cubes the ground state is simple and the gap is at least 1/32. No computable bound controls when the corner reading settles.
- **Theorem F** uses a family of tables of norm below one on open squares. For each computable shift in the stated ball, the matching index can depend on that shift. The planar construction also answers Miękisz’s Open Problem 1 for a uniquely ergodic aperiodic system of finite type. [Miękisz, arXiv:2611.16685](https://arxiv.org/abs/2611.16685)

The companion paper treats small iid Hermitian disorder on cubes. [Companion preprint](https://doi.org/10.5281/zenodo.25026451)

## Formal verification

The archive includes the manuscript and LaTeX sources, five finite checks with expected JSON outputs, and two Lean 4 developments with build receipts. The cubic logic uses the spectral seed theorem as a hypothesis. The planar reduction takes a finite base rule and the histogram, stability and two-wall estimates as inputs.

From each Lean directory, run `lake exe cache get` and then `lake build` with its pinned toolchain. Appendix A explains the scope of the proofs and relates the original cubic numbering to this manuscript.

- [Cubic logic core](paper/anc/lean/README.md) · [Build and audit receipt](paper/anc/lean/RECEIPT.md)
- [Planar reduction](paper/anc/planar-lean/README.md) · [Named inputs and scope](paper/anc/planar-lean/STATEMENT-MISMATCHES.md) · [Build and audit receipt](paper/anc/planar-lean/RECEIPT.md)

## Archive contents and build

The 99-page manuscript, LaTeX source, both abstract forms and build script are in `paper/`. Run `python -I -B build.py` there with pdfLaTeX available. The script runs three passes in a fresh directory, checks the final log and copies the result to `main.pdf`. Verify the distributed files from the repository root with `sha256sum -c SHA256SUMS`.

## Run the finite checks

Run these commands from the repository root. The planar checks use NumPy. Compare each program’s standard output with the adjacent `.expected.json` file, allowing for platform line endings.

```sh
python -I -B paper/anc/programs/finite_examples.py
python -I -B paper/anc/planar/boxes_exact.py
python -I -B paper/anc/planar/boxes_raster.py
python -I -B paper/anc/planar/layout_forward.py
python -I -B paper/anc/planar/layout_inverse.py
```

The cubic examples check 5,110 selector words and exact gauge identities. The two box programs compare primitive configurations using packed integer keys and modular fingerprints respectively. Fingerprints can collide. The two layout programs compute the same reduced routing and address data in opposite directions. Appendix B describes the scope of each check.

## Version history

- Version 3.0.1 [10.5281/zenodo.24994904](https://doi.org/10.5281/zenodo.24994904)
- Version 3.0.0 [10.5281/zenodo.24989600](https://doi.org/10.5281/zenodo.24989600)
- Version 2.1.0 [10.5281/zenodo.24966532](https://doi.org/10.5281/zenodo.24966532)
- Version 2.0.0 [10.5281/zenodo.24869264](https://doi.org/10.5281/zenodo.24869264)
- Version 1.0.0 [10.5281/zenodo.24853343](https://doi.org/10.5281/zenodo.24853343)

## Assistance and responsibility

Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Sol and GPT-6.2 Astra assisted with this work. The authors take responsibility for every claim. See “How this work was done” in the paper.

## Citation and licence

Douglas, Seth, and Nidhal Mghirbi (2026). *Spectral-gap undecidability is not fine-tuned*. Version 4.0.0. Zenodo. [Archive DOI](https://doi.org/10.5281/zenodo.24853342)

The paper and documentation are licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
