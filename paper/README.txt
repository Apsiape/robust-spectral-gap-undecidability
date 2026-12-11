Spectral-gap undecidability does not require fine-tuning
Robustness to shared perturbations on open lattices in one, two and three dimensions
Version 5.0.0, December 2026

Can a small error in a local interaction make the spectral gap decidable? We construct computable families on open chains, squares and cubes for which the answer is no. Given a family index, an algorithm must distinguish two cases. In the first, all sufficiently large samples have a unique ground state and a gap bounded below by a positive constant. In the second, the energy levels fill an interval above the ground energy as the sample grows. No algorithm that halts on every index can separate these cases. Add the same small Hermitian error to every block for all indices and sizes. On chains and squares, an error that allowed a decision algorithm would itself have to encode the halting problem. Almost every error preserves undecidability. On cubes every error in the ball is allowed. A second cubic construction tolerates any Hermitian field below an explicit, extremely small radius. The error can vary among blocks 65 sites wide in each direction. Each block keeps its error across indices and as the cubes grow from a fixed corner. A separator would locate the crossing of two sector energies at zero field by successively halving an interval and continuing the crossing curve to zero. In two restricted classes of chains, one arbitrarily small change makes it possible to decide which inputs are gapped, gapless or neither.

Preprint. Version 5.0.0. The text is licensed under CC BY 4.0. Programs and Lean code are available under MIT or Apache-2.0. Theorem G treats open chains under every small common computable Hermitian shift. Corollary 2.2 shows that on chains and squares a shift permitting a computable separator must compute the halting set. Almost every shift in the stated balls preserves undecidability. Proposition 27.3 shows that generic robustness requires a continuum of traceless limiting tables. The chain fragility results give decidability after arbitrarily small changes for two restricted classes, chains with energetically accessible cuts and quadratic fermion chains. Theorem H covers every sufficiently small site-dependent Hermitian field shared across the family and sizes on corner-fixed cubes. The questions table records the answers to Miękisz's 1999, 2025 and 2026 questions on strict boundaries and ground-state stability. Added Lean cores for chains (142 targets) and the local field (154 targets). The previous version is 4.0.1 (10.5281/zenodo.25077493).

Run python -I -B build.py in this directory with pdfLaTeX installed.
The script runs three passes in a fresh directory and copies the checked PDF to main.pdf.
The arXiv manifest 00README.json selects main.tex and pdfLaTeX on TeX Live 2025.
The two forms of the abstract are abstract-text.tex and abstract.txt.

The folders anc/lean/, anc/planar-lean/, anc/chain-lean/ and anc/local-field-lean/
contain the four Lean cores. The five cubic and planar programs in anc/programs/
and anc/planar/ have matching .expected.json outputs. The planar examples use NumPy.
Appendix B describes the chain and local-field programs and the shipped tables.
