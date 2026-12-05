# Spectral-gap undecidability survives every small translation-invariant perturbation of the same range in three dimensions

Seth Douglas and Nidhal Mghirbi. Preprint, version 1.0.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24853342) (all versions); version 1.0.0: [10.5281/zenodo.24853343](https://doi.org/10.5281/zenodo.24853343).

## Abstract

The theorem of Cubitt, Pérez-García and Wolf states that no algorithm decides whether a translation-invariant quantum spin Hamiltonian is gapped or gapless. The authors wrote that they did not know how stable this is to small deviations. We prove that in three dimensions undecidability survives every small translation-invariant error of the same range, without a protecting symmetry. There exist a computable family of fixed-range Hamiltonians on open cubes and a radius r>0 such that, for every translation-invariant perturbation V of the same range with norm below r, added to every member, no algorithm separates the gapped members from the gapless ones. The perturbation acts on the whole site space and may have noncomputable coefficients. Which members are gapped changes with V, and we show that it must. A computation decides whether two static gauge charges lie in one connected component, where they neutralize and the ground state is unique and gapped, or in two, where screening forces a particle onto a boundary edge whose motion fills a dense band at the bottom of the spectrum. The constants are shown to exist rather than computed. Under the common translation-invariant error every member on tori is neither gapped nor gapless. On cubes grown from a fixed corner, every bounded iid law of signed occupation energies in the same ball also leaves the two promises almost surely inseparable, with one field shared by all inputs. In the plane, we prove that the stability method used here cannot protect a reference whose local order varies macroscopically in space, such as a tiling pattern. We also prove that one two-dimensional Hamiltonian keeps a gapless edge band under every small translation-invariant perturbation of the same range, without an imposed symmetry.

## Results

- **Theorem A.** On open three-dimensional cubes there is a computable family with fixed site dimension and range R and a dyadic radius r > 0. For every common translation-invariant Hermitian side-R perturbation V of norm below r, the gapped and gapless index sets are computably inseparable. V acts on the full site space and may have noncomputable coefficients. Which inputs are gapped varies with V.
- **Theorem B.** One fixed square-lattice Hamiltonian on open squares retains a gapless band under every sufficiently small translation-invariant Hermitian perturbation of its range, without an imposed symmetry. One forced charge on a boundary edge carries the band.
- **Proposition 11.1.** If a single radius preserves every label of a bounded computable family in a finite-dimensional table space with finitely many labels, each label set is decidable. For the family of Theorem A, the gapped index set is constant on no nonempty open subset of the perturbation ball.
- **Theorem C.** On the interleaved family, every bounded iid law of scalar occupation energies in the radius-r ball almost surely leaves the gapped and gapless sets computably inseparable. A single sampled field is shared by all inputs and all anchored open cubes. Either sign, atoms and noncomputable laws are allowed.
- **Proposition 12.1.** On anchored open cubes, one arbitrarily small site-dependent field pins the screening particle on rejection and makes every unshifted seed of the even family gapped, including the parity diagnostic.
- **Section 13.** For planar periodic wiring whose predicates use residues and capped boundary distances, with terminals in computably bounded corner boxes, a protected component switch cannot encode halting in eventual connectivity. For the specified periodic finite-group controllers on three-tori with independent source blocks and massive readers satisfying the two-sided comparison, an arbitrarily small common shift makes the strict gap promises decidably separable. On open squares the comparator bounds the sum of squared deviations of a fixed local readout from its spatial mean by a constant times the side length divided by the comparison gap. Macroscopic contrast rules out a size-independent positive comparison gap for this method.

## Scope

- The local dimension, range and perturbation radius are shown to exist. Their numerical values are not computed.
- Gaplessness here means that the edge band fills a window of positive, input-dependent width above the actual finite-volume ground energy, with mesh tending to zero on all sufficiently large sides.
- Under every common translation-invariant perturbation in the ball, every input on three-tori meets neither spectral promise.
- The disorder theorem covers scalar occupation energies only.
- Robust spectral-gap undecidability in the plane remains open.

## Archive contents

- `paper/main.pdf` is the manuscript. The directory also contains the LaTeX sources, both forms of the abstract, the build script and a plain-text description.
- `paper/programs/` contains the finite illustrations and their `README.txt`.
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

## Note on AI assistance

The language models Claude Opus 5.5, Claude Fable 5.2, GPT-6.2 Sol and GPT-6.2 Astra assisted with this work; the authors take responsibility for every claim (see "How this work was done" in the paper).

## Citation and license

Douglas, Seth, and Nidhal Mghirbi (2026). *Spectral-gap undecidability survives every small translation-invariant perturbation of the same range in three dimensions*. Version 1.0.0. Zenodo. https://doi.org/10.5281/zenodo.24853343. [Citation metadata](CITATION.cff)

The paper and documentation are licensed under CC BY 4.0. The build script and the contents of `paper/programs/` are available under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
