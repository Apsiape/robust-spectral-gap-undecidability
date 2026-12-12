Spectral-gap undecidability does not require fine-tuning
Robustness to shared and local perturbations, with and without boundaries
Version 6.0.0, December 2026

Can small errors in a local interaction make the spectral gap decidable? We construct computable families for which no algorithm separates the gapped and strongly gapless inputs, even if the algorithm is tailored to the particular error. Fix the error across inputs and sample sizes. On open cubes grown from a fixed corner, arbitrary Hermitian errors may vary between $3\times3\times3$ blocks. Their supremum norm may be any value below $2^{-64}$ times the supremum of the local interaction norms. No corrections are needed. On rings we allow one Hermitian two-site error of norm below $1/8$ on every bond, with both promises tested at all sufficiently large lengths. Both results include noncomputable errors. For a different open-cube family, a spatially uniform shift admits a relative radius of at least one. For our open-chain and open-square families, a separator within the respective uniform-error balls would imply that the shift computes the halting set. If a uniform error may change with size, every bounded computable family on fixed blocks admits arbitrarily small such errors yielding a computable separator.

Preprint. Version 6.0.0. The text is licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0. The 14-page overview compares the geometries, error bounds and proof methods. Theorem I gives a relative radius of at least 2^-64 for arbitrary Hermitian site disorder on corner-fixed open three-dimensional cubes, with J ≤ 452000. Each 3×3×3 block keeps its error across inputs and sizes. Theorem J covers rings without boundaries under every translation-invariant Hermitian two-site error of norm below 1/8, including noncomputable errors. Corollary 43.1 extends the same enumeration to the open unit ball. For the open-cube conclusion of Theorem A, Corollary 26.2 gives relative radii of at least 1/4 at fixed scale and one when the scale is indexed. Proposition 27.4 explains why the field must be shared across sizes. Allowing even a spatially uniform shift to change with size admits arbitrarily small computable shifts that permit a separator for any bounded uniformly computable family on fixed blocks. A new 152-target Lean core checks the conditional readout of I and reduction of J. The revision corrects the contraction estimate and notation in H, clarifies the chain iteration and establishes computability of the planar interpreter bound. It makes the separator, strict supremum and family quantifiers explicit and clarifies the classical conclusions, site dimensions, convergence and form estimates. In J it specifies how to clear and restore a neighboring request, charge paths to global edges, reserve the suffix after acquisition, start the weighted bound at twice A for one fixed line interaction and enforce coordinate agreement on every traversed arm. The previous version is 5.0.0 (10.5281/zenodo.25106124).

Run python -I -B build.py in this directory with pdfLaTeX installed.
The script runs three passes in a fresh directory and copies the checked PDF to main.pdf.
The source manifest 00README.json selects main.tex and pdfLaTeX on TeX Live 2025.
The two forms of the abstract are abstract-text.tex and abstract.txt.

The folders anc/lean/, anc/planar-lean/, anc/chain-lean/, anc/local-field-lean/
and anc/additions-lean/ contain the five Lean cores. Table 22 and Appendix A.4
describe the hypotheses for the conditional implications in I and J.
The five cubic and planar programs in anc/programs/
and anc/planar/ have matching .expected.json outputs. The planar examples use NumPy.
Appendix B describes the chain and local-field programs and the shipped tables.
Appendix B.3 describes the seven checks in anc/radius/ and anc/rings/.
