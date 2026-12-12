Undecidability of the spectral gap under local errors
Arbitrary disorder on open cubes and uniform shifts on nearest-neighbour rings
Seth Douglas and Nidhal Mghirbi, December 2026

Theorem A treats arbitrary Hermitian disorder on each side-three block of a cube grown from a fixed corner. Theorem B treats a common Hermitian shift of norm below one on every bond of a ring. In both cases an error is fixed across inputs and sample sizes.

Building the paper
------------------
From this directory run

    python -I -B build.py

The script makes three pdfLaTeX passes in a fresh subdirectory, checks the final log and writes main.pdf. To retain the logs, pass --build-dir followed by a new or empty directory. An ordinary three-pass pdfLaTeX build of main.tex also works. The bibliography is in references.tex. The source manifest 00README.json selects pdfLaTeX on TeX Live 2025. The text in abstract.txt is identical to abstract-text.tex.

Supporting material
-------------------
Appendix A describes the 152 targets shared by the two conditional implications. The unmodified project and Linux instructions are in paper/anc/additions-lean of the linked v6.0.0 release. The physical premises, the extension to the open unit ball and the four limits in Section 3 are mathematical arguments in the paper.

The command block in formal.tex can be copied directly. Keep the two spaces before SOURCE.sha256 in the printf format string.

Appendix B lists two cube programs in anc/radius and five ring programs in anc/rings. Use Python 3.13 and its standard library on copies. Keep certify.py and verify.py in one working directory and run them in that order as described in Appendix B. Compare the generated .run.json file with the record next to the original script.

Archive and rights
------------------
This paper refocuses the two constructions and the four general limits in "Spectral-gap undecidability does not require fine-tuning", version 6.0.0, by the same authors. The proofs have been reorganized and the exposition revised.

Archive for all versions    https://doi.org/10.5281/zenodo.24853342
Archived longer paper       https://doi.org/10.5281/zenodo.25118381
Public source and licences  https://github.com/Apsiape/robust-spectral-gap-undecidability/tree/v6.0.0

Copyright 2026 Seth Douglas and Nidhal Mghirbi.
Text and documentation are licensed under CC BY 4.0.
Programs and Lean sources are available under MIT or Apache-2.0, at your option.
