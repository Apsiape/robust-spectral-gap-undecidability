# Undecidability of the spectral gap survives every small translation-invariant perturbation of the same range in three dimensions

Seth Douglas and Nidhal Mghirbi. Preprint, version 2.1.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24853342) (all versions); version 2.1.0: [10.5281/zenodo.24966532](https://doi.org/10.5281/zenodo.24966532); version 2.0.0: [10.5281/zenodo.24869264](https://doi.org/10.5281/zenodo.24869264); version 1.0.0: [10.5281/zenodo.24853343](https://doi.org/10.5281/zenodo.24853343).

## Abstract

The undecidability of the spectral gap, a theorem of Cubitt, Pérez-García and Wolf, concerns exactly specified interactions. Does it survive small unknown systematic errors in the couplings? We prove that in three dimensions it does. One computable family and one radius serve every translation-invariant perturbation of the same range within that radius, including ones that break all other symmetries or have noncomputable coefficients: with one such perturbation added to every member, no algorithm given a member's index separates gapped from gapless members on open-boundary cubes, whatever it answers on members that are neither. The set of gapped members changes inside every open ball of these perturbations; the undecidability does not. The family holds shifted copies of each program; those that nearly cancel the perturbation are gapped if it halts and gapless otherwise. In the unperturbed model, halting lets two static Z₂ gauge charges neutralize, leaving a unique gapped ground state; otherwise a charge is forced onto a cube edge, whose levels fill a window starting at the ground energy as the cube grows. Further results cover classes of iid disorder and a uniformly gapped host in which a defect's position encodes the program and a corner reading, stable under small site-dependent errors of any prescribed range, eventually gives its halting status, though no computable bound says when. In one dimension, by contrast, an arbitrarily weak common field makes the problem decidable for the family of Bausch et al., as Castilla-Castellano and Lucia showed. In two dimensions, the setting of the original theorem, the question is open: a fixed planar interaction keeps a gapless edge band on open squares under every such perturbation, but the planar wirings treated here cannot protect the switch that joins the two static charges in one component exactly when the program halts.

## Results

The theorem of Cubitt, Pérez-García and Wolf states that the spectral gap is undecidable.

- **Theorem A.** On open three-dimensional cubes, one computable translation-invariant family with fixed site dimension and range and one dyadic radius work for every common Hermitian perturbation of that range and norm below the radius. The gapped and gapless index sets have no decidable separator. The perturbation acts on the whole site space and may have noncomputable coefficients. A fixed diagnostic index is neither throughout the ball; on tori every index is neither.
- **Theorem B.** One fixed square-lattice Hamiltonian on open squares retains a gapless band under every sufficiently small common translation-invariant Hermitian perturbation of its range, without a symmetry restriction. One forced charge on a boundary edge carries the band.
- **Theorem C.** For every bounded iid law of scalar occupation energies in the stated ball, almost surely a single field shared by all inputs and all anchored open cubes leaves the gapped and gapless sets computably inseparable. Either sign, atoms and noncomputable laws are allowed.
- **Theorem D.** One fixed three-dimensional host takes its input p in a defect at (2^p, 0, 0). For each prescribed error diameter, one local-norm radius protects every eligible anchored cube against arbitrary spatially varying Hermitian errors, which may vary with the volume. Its ground state is simple and its gap is at least 1/32. The corner expectation differs by less than 1/4 from a computable finite-square halting bit. The eventual thresholded answer has no total computable stabilization bound. At zero error both corner sectors occur as octant local ground states.
- **Theorem E and Corollary 2.2.** A different computable rational Hermitian family in dimension 90 and range 9 admits every iid Borel law of full Hermitian tables in one closed norm ball. Almost surely one sampled field, shared by all inputs and sizes, leaves the gapped and gapless sets without a decidable separator. The family, qubit count and dyadic radius precede the law. Atoms, singular laws, noncomputable laws and point masses are allowed; the corollary gives every common Hermitian table in the closed ball.
- **Theorem 12.1.** In three dimensions, the family, site space, range and radius of Theorem A can also admit iid occupation energies together with independent complex amplitude increments on the programmed reject-edge hops, with the theorem's amplitude and closed table-norm bounds. Almost surely one field shared by all inputs and anchored open cubes preserves inseparability. Atoms, singular laws, noncomputable laws and point masses are allowed. Rare edge stretches give spectral density; no transport is asserted.
- **Proposition 11.1.** If one radius preserves every label of a bounded computable family in a finite-dimensional table space with finitely many labels, every label set is decidable. For Theorem A the gapped index set is constant on no nonempty open subset of the perturbation ball.
- **Proposition 12.2.** One arbitrarily small site-dependent field pins the screening particle on rejection and makes every unshifted seed of the even family gapped, including the parity diagnostic.
- **Theorem 13.2 and Remark 13.3.** For computed planar wiring over a homogeneous blank minimizing the bulk density, a common arbitrarily weak native-range diagonal field confines every exact uncharged word minimizer to a computably bounded boundary frame. Subject to the theorem's decoding and protection hypotheses, eventual connectivity on those minimizers cannot encode halting. The zero-field example retains a halting-dependent seam; sources and screening enter only the readout. Near-minimizers, hierarchical bulks without a single-letter density minimizer and nonlocal sector energies lie outside this statement.
- **Proposition 13.8 and Corollary 13.9.** For nonperiodic planar tree lifts with connected fibres, the stated area-growth hypothesis yields a fixed-support obstruction to the quantum protection tests. For native-range readable grids with the stated low-energy and zero-density hypotheses, every positive line price gives a ceiling on chart resolution in any fixed energy window. Whole-side grids obey the corresponding bounded-spacing or diverging-spacing alternative. The bounded-resolution halting consequence requires the stated effective lower bound on per-input tolerance.
- **Section 13.** The periodic planar component obstruction, the specified periodic finite-group controller obstruction on three-tori, and the planar contrast bound retain their architectural hypotheses. They restrict this mechanism and its comparison criterion.

## Scope

- The fixed constants and perturbation radii are shown to exist rather than computed. Theorem E is in dimension 90; its displayed qubit count belongs to this compiler. General iid Hermitian disorder in three dimensions remains open.
- Gaplessness refers to spectral density above the actual finite-volume ground energy. The disorder results assert no transport or extended states.
- Under every common translation-invariant perturbation in Theorem A's ball, every input on three-tori meets neither spectral promise. Theorem E uses a different family and carries no diagnostic or torus assertion.
- Theorem D concerns an anchored open-cube procedure. Its error radius and size threshold are chosen after the prescribed error diameter. At zero error both octant corner sectors occur.
- The planar obstructions retain their stated architectural and energy-selection hypotheses. Robust spectral-gap undecidability in the plane remains open.
- Theorem 2.1 supplies the spectral hypothesis in the formalization. Its proof and the finite-square geometry of Lemma 3.1 are outside the Lean development.

## Formal verification

Lean 4 with Mathlib verifies Proposition 11.1 and its consequences, the list and effective index of Section 9.1, and the unbounded interpreter of Lemma 3.1. From the named hypothesis `SeedsTheorem` (Theorem 2.1), Lean derives that no decidable separator exists for any Hermitian perturbation in Theorem A’s open ball. From `lean/`, run `lake exe cache get` and `lake build`. The audit instructions and clean-clone receipt give the comparator command, the export hashes and both kernel verdicts. [Build and audit instructions](lean/README.md) · [Clean-clone receipt](lean/RECEIPT.md)

## Version history

Version 2.0.0: [10.5281/zenodo.24869264](https://doi.org/10.5281/zenodo.24869264).

Version 1.0.0: [10.5281/zenodo.24853343](https://doi.org/10.5281/zenodo.24853343).

## Archive contents

- `paper/main.pdf` is the 75-page manuscript. The directory also contains the LaTeX sources, both forms of the abstract, the build script and a plain-text description.
- `paper/programs/` contains the finite illustrations, the density instruction data and their `README.txt`.
- From the archive root, verify every file listed in `SHA256SUMS` with `sha256sum -c SHA256SUMS`.

## Build the paper

From `paper/`, with Python 3.8 or later and pdfLaTeX installed, run

```sh
python build.py
```

The script builds in a fresh temporary directory, checks the final log and copies the PDF to `main.pdf`. To build directly with pdfLaTeX, run three passes from `paper/`.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

## Run the programs

From `paper/programs/`, run the finite examples with Python 3.8 or later. They use only the standard library.

```sh
python -I -B finite_examples.py
```

The program enumerates short selector words and compares their exact rational energy excess with the Hamming bound. On a 3-by-3 sheet it compares reduced density matrices for exterior charge positions, including a patch containing the source, and evaluates the Wilson-edge matrix element. A bare tree illustrates how an electric field distinguishes strings. A rational Rayleigh quotient illustrates detachment under a strong end attraction. The output is JSON. All arithmetic is integer or rational. The proofs for arbitrary sizes and the halting reduction are in the paper. See [the program description](paper/programs/README.txt).

The data file `paper/programs/density-instructions.json` supplies the finite density-predicate instruction listing used by the compiler in Section 15. It accompanies the paper's explicit instruction interpretation and is not a separate executable.

## Note on AI assistance

The language models Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Sol and GPT-6.2 Astra assisted with this work; the authors take responsibility for every claim (see "How this work was done" in the paper).

## Citation and license

Douglas, Seth, and Nidhal Mghirbi (2026). *Undecidability of the spectral gap survives every small translation-invariant perturbation of the same range in three dimensions*. Version 2.1.0. Zenodo. https://doi.org/10.5281/zenodo.24853342. [Citation metadata](CITATION.cff)

The paper and documentation are licensed under CC BY 4.0. The build script, the contents of `paper/programs/` and the Lean code in `lean/` are available under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
