Spectral-gap undecidability is not fine-tuned
Robustness to translation-invariant perturbations on open squares and cubes
Version 4.0.0, December 2026

The spectral gap determines whether low-temperature excitations can cost arbitrarily little energy. Can coupling errors erase spectral-gap undecidability? With open boundaries, it survives any sufficiently small Hermitian shift on the cube stencil, including noncomputable ones. On squares it survives computable 3×3 shifts of operator norm below 1/16, with original table norms below one. The same shift matrix is added at every block and to every family member. For each shift, no algorithm on the family index separates unique ground states with lasting gaps from spectra becoming dense just above the ground energy as samples grow. A companion paper covers small iid disorder on cubes. Pattern counts differ from those in a fault-free square by at most a fixed allowance plus a fixed amount per failed test. The planar verifier answers Miękisz's Open Problem 1 with a uniquely ergodic aperiodic system of finite type with the strict boundary property. Its invariant measure remains the unique translation-invariant ground-state measure at zero temperature under sufficiently small translation-invariant perturbations of any fixed range.

Preprint. Version 4.0.0. Text: CC BY 4.0. Programs and Lean code: MIT or Apache-2.0. Theorem F extends spectral-gap undecidability to open squares under every common computable Hermitian shift on the 3×3 stencil of operator norm below 1/16. The planar verifier gives the strict boundary property and stability at zero temperature. Theorems A, B and D retain the cubic, edge-band and impurity results. The companion paper covers iid disorder on cubes. Version 4.0.0 corrects three points in v3.0.1 by qualifying the homogeneous-vacuum obstruction for rank-one components, requiring the reference-band projector to have positive rank and a nonempty complement for all sufficiently large sizes, and counting two gauge components on the open cube. Previous version: 3.0.1 (10.5281/zenodo.24994904).

Run python -I -B build.py in this directory with pdfLaTeX installed.
The script runs three passes in a fresh directory and copies the checked PDF to main.pdf.
The arXiv manifest 00README.json selects main.tex and pdfLaTeX on TeX Live 2025.
The two forms of the abstract are abstract-text.tex and abstract.txt.

The directories anc/lean/ and anc/planar-lean/ contain the cubic and planar Lean cores.
The five programs in anc/programs/ and anc/planar/ each have a matching .expected.json file.
The planar examples use NumPy. The repository README lists the commands.
