# Undecidability of the spectral gap under local errors

*Arbitrary disorder on open cubes and uniform shifts on nearest-neighbour rings*

Seth Douglas and Nidhal Mghirbi. Preprint, version 7.1.0, December 2026. [Archive DOI](https://doi.org/10.5281/zenodo.24853342) (all versions). Version 7.1.0 [DOI 10.5281/zenodo.25265993](https://doi.org/10.5281/zenodo.25265993).

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Citation](CITATION.cff) · [Complete earlier paper](https://doi.org/10.5281/zenodo.25118381)

## Abstract

The spectral gap can remain undecidable even when every local interaction is perturbed. We give two computable families of quantum spin Hamiltonians. On open cubes grown from a fixed corner, each $3\times3\times3$ block may carry a different Hermitian error, with supremum norm below $2^{-64}$ times the supremum of the clean local norms. No counterterms are needed. On nearest-neighbour rings we take all rational Hermitian two-site interactions of norm below one, at any sufficiently large fixed site dimension divisible by four. We allow any common Hermitian shift of norm below one on every bond. Fix the errors across inputs and sizes, even if their entries are noncomputable. No algorithm tailored to those errors can separate the indices with an eventually simple ground state and a positive uniform gap from those with spectra becoming dense in an interval of fixed positive width above the actual ground energy. Both tests use all sufficiently large sizes. The set of gapped indices changes within every open subball. If a uniform shift may vary with size, every bounded computable family on a fixed local space and stencil admits arbitrarily small computable shifts for which a separator exists.

**Keywords** — spectral gap, computable inseparability, disorder, quantum spin rings

## Reading the focused paper

Both theorems appear on [page 4](paper/main.pdf#page=4). In both cases, the algorithm gets only the family index. The error stays fixed as the index and sample size change.

| Result | Allowed error | Where to find the proof |
|---|---|---|
| Theorem A · open cubes | One arbitrary Hermitian error at each block anchor. The supremum norm must be strictly below 452000 × 2⁻⁶⁴. The relative radius is at least 2⁻⁶⁴. | [Cube dependency map, p. 10](paper/main.pdf#page=10) and §§4–8 |
| Theorem B · rings | The same two-site shift on every bond, with norm strictly below one. Both promises use every sufficiently large length. | [Ring dependency map, p. 62](paper/main.pdf#page=62) and §§9–13 |

[Section 3](paper/limits.tex) gives four limits on robustness. A common radius preserving every label would make the labels decidable. The gapped set changes on every open subball, and generic undecidability requires a continuum of limit points after scalar parts are removed. Even arbitrarily small computable shifts can make the promises separable if the shifts vary with size.

## What changed in version 7.0.0

Theorem A was Theorem I in [version 6.0.0](https://doi.org/10.5281/zenodo.25118381). Theorem B combines Theorem J with Corollary 43.1. [Lemma 13.1](paper/main.pdf#page=104) gives the reindexing from radius 1/8 to the full open unit ball. The other constructions and the fragility results remain in that 319-page archive.

The new presentation gives the local matrix dimensions and separates the two proof paths. It details the cube station spacing, convergence and interpolation estimates. For rings it specifies the two protected copies, the interpreter packets and the error measured from the actual minimum energy. [Section 14](paper/discussion.tex) discusses the remaining questions for site-dependent disorder on open chains, open squares and periodic volumes.

## Build and verify

Verify the distribution from the repository root with `sha256sum -c SHA256SUMS`. To rebuild the 110-page manuscript, run `python -I -B build.py` inside a copy of `paper/` with pdfLaTeX available. The [build script](paper/build.py) makes three passes, checks the final log and writes `main.pdf`. The [source manifest](paper/00README.json) selects TeX Live 2025.

### Seven finite calculations

[Appendix B](paper/programs.tex) describes the tests. These commands use Python 3.13 and its standard library. Run them from the repository root in a POSIX shell. They leave the original JSON records untouched. The second cube program reads the certificate made by the first.

```sh
set -eu
base="$PWD/paper/anc"
scratch=$(mktemp -d)
for group in radius rings
do
    mkdir "$scratch/$group"
    cp "$base/$group/"*.py "$scratch/$group/"
done
cd "$scratch/radius"
python -I -B certify.py
python -I -B verify.py
cd "$scratch/rings"
for test in codes cover layout signal strip
do
    python -I -B "$test.py"
done
for group in radius rings
do
    for ref in "$base/$group/"*.run.json
    do
        diff --strip-trailing-cr "$ref" "$scratch/$group/$(basename "$ref")"
    done
done
```

### Lean scope

[Appendix A](paper/formal.tex) describes the conditional cube readout and the radius-1/8 ring reduction. The [Lean project and its receipt](https://github.com/Apsiape/robust-spectral-gap-undecidability/tree/v6.0.0/paper/anc/additions-lean) remain in version 6.0.0. The paper supplies the physical and analytic arguments, the extension to the unit ball and the four limits in Section 3.

## Version history

- Version 6.0.0 [10.5281/zenodo.25118381](https://doi.org/10.5281/zenodo.25118381)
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

Douglas, Seth, and Nidhal Mghirbi (2026). *Undecidability of the spectral gap under local errors*. Version 7.0.0. Zenodo. [Archive DOI](https://doi.org/10.5281/zenodo.24853342)

The paper and documentation are licensed under CC BY 4.0. Code is available under MIT or Apache-2.0, at your option. [Licensing details](RIGHTS.md)
