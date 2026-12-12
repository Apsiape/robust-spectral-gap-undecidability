# Acceptance receipt for Theorems I and J

The 152 targets in [the target list](scripts/targets.txt) cover two conditional implications and their supporting results. The [scope statement](STATEMENT-MISMATCHES.md) lists the physical, spectral and analytic inputs.

## Checks

| Check | Result |
|---|---|
| Generation and build | Both generators reproduced their products. Lake completed 3,648 jobs for the proof library and 3,647 for the separate Challenge. |
| [Axiom report](AXIOMS.txt) | All 152 targets. The Solution closure uses only propext, Classical.choice and Quot.sound. |
| Structural comparison | 37,989 Challenge declarations and 54,788 Solution declarations. All 152 signatures and 37,836 shared non-target declarations matched. Only the Challenge placeholder axiom was skipped. |
| Kernel replays | Lean (leanchecker --from-export) and nanoda_bin independently accepted the same Solution export. The nanoda check used one worker and treated unlisted axioms as hard errors. |
| Lake comparator | The comparator with [comparator.json](comparator.json) accepted the solution in both kernels. |
| Source integrity | The [source manifest](SOURCE.sha256) was identical before and after acceptance. |

The comparison templates in [Challenge.lean](Challenge.lean) contain the intentional placeholders. Neither kernel needs those placeholders to check the proof library. The signatures are generated from the formalization. Their agreement does not verify the physical premises.

## Toolchain and exports

Acceptance on 12 December 2026 used Lean 4.35.0 for x86_64 Linux, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Lake 5.0.0-src+eb6cafb, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and bubblewrap 0.9.0. The [build instructions](README.md#reproduction) use one Lean worker. The memory check waits for at least 8 GiB available before each stage. The following hashes identify the accepted exports. Reproduction regenerates them locally.

| File | Bytes | SHA-256 |
|---|---:|---|
| SOURCE.sha256 | 5611 | 8fd2de8d049c353e0ab38fb75c9a580a9b30c26b3cb5489fcd91c25da96fd386 |
| .lake/audit/Challenge.ndjson | 219415632 | 4002ca49c756a9c13397a82f90fe92c10efca3a7e5943586cba6cf234b727959 |
| .lake/audit/Solution.ndjson | 365548599 | 87db9546f2516a152f0e51a358847a59d28b5cab01765287b5c6f81b68dc110b |

## Generators

| Generator | SHA-256 | Products |
|---|---|---|
| [gen_arithmetic.py](scripts/gen_arithmetic.py) | 412885b2881f4a895c2f85873bb5b41bff3d01e66b5bec6adef8a366dce0af17 | Additions/Arithmetic.lean |
| [gen_challenge.py](scripts/gen_challenge.py) | 451527935c3a07764e52a923d9d978b3eb6eba9465d22492a5045c1906d6fdcb | Challenge.lean, Additions/Solution.lean, Additions/Audit.lean, comparator.json, scripts/targets.txt |
| [source_manifest.py](scripts/source_manifest.py) | fab3daca902ac75a0119877c612cbd3d4adaf37918cf9a73e708b7028d35ac43 | SOURCE.sha256 via standard output |

The finite facts include the debit, reserve, row sum, shifted endpoints, both field budgets, contour ratio, first length and two splitting estimates. Lean checks these by rational or integer normalization. No large table of powers, net, or program rows is trusted. The general results use proofs for arbitrary indices. The generators can be checked without writing their products.

```sh
python3 -I -B scripts/gen_arithmetic.py --check
python3 -I -B scripts/gen_challenge.py --check
python3 -I -B scripts/source_manifest.py | cmp - SOURCE.sha256
```

## Distribution manifest

All 63 entries in the accepted source manifest match byte for byte. The source manifest digest is 8fd2de8d049c353e0ab38fb75c9a580a9b30c26b3cb5489fcd91c25da96fd386. The distributed documentation uses the manuscript numbering. This list covers all 68 shipped files apart from this receipt. Its SHA-256, computed in UTF-8 with a final LF, is 85e00a108f480346c0449229ea9890695620ad3afdc67f53ed04ec9d63f7a510.

```text
fde850d24186b6e99c8c0debd641fb3ab85198b109eb66f71a1fea02bd6ea1b3  .gitignore
4b318f16b621a6a5c6a4ac754f87af893f2c929ba31f196a07d1251ab786200e  AXIOMS.txt
3ca4ee8872aa95b5b9b058a1e5a18524e152da077911b388d781e6cf942c1f19  Additions/Arithmetic.lean
f70d2e333dbd4ff3b036f91b04cb3c0790fceef0a49ccf25a86f48471b9e9bd1  Additions/Audit.lean
8b5904c81147651711d7cedf30a9cfcc4a4c28767540d283717484e482021da8  Additions/Bidiagonal.lean
fcb1021cec64fc54e326a47db7238f1021fb8c77b1b4717f6c55520d46b2242b  Additions/Clean.lean
746351c6853948f0c0fb3749dcd1f1245c1d2b8002b8eb696a54a4406df67f4d  Additions/Counts.lean
762cc0b019982530d5f68816181f089f3f2598d66e1227013b75239d350fa181  Additions/Growth.lean
8a77adb5f902e21188dfbb7b479af7e158de540e5e68d7dfe11ab638130178e4  Additions/Height.lean
bc8726d3d4ac4d70deabd1dc17947c91c719f894c7aed89db07781f0e15771d9  Additions/Order.lean
86d91d848da24e8e134a8ab63760be624ed139590206e377742d3d61b664f9d4  Additions/Ordinary.lean
9d47cc63ccaa66393245a6c967ed8f94bc35273314fa83dcbd26a66ab8b01544  Additions/PriceOrder.lean
8125689f968530e2e6aa49e8bb417cdd2f8364e6f79c436bc62589f51d1daca7  Additions/Programs.lean
d2921e809c44f1fb04ce33c0437d884b1091a9b8f6737bc9fba009367d53ffaf  Additions/Radius.lean
15c07eaa971b1b441ce3205cb96ddb9470e52cc3c27164cd3b3b9141f53bbba5  Additions/Repair.lean
09700910cbb3e0e57d2ab2e9dd3d87fe1a5645c0288f0c98702806325fbcd287  Additions/RingOrder.lean
ffd512fa2b0bd28ce5c1253d054731bced7421ee3d81487b61801592d2d34123  Additions/Rings.lean
e4ce16d6229d67f5e5d45cf591812b608912df8c125b516c54f50040361629bb  Additions/Shift.lean
f66f51f6d8c4a9da55db770372f49124d5a17f228e44985b8031f9dd2ece1e85  Additions/Solution.lean
79fe248d38ed142a64a0e81decd180132d19e2117bbc984643da913eb2126f01  Additions/Stations.lean
19e18b0b6f3a1a62021f9be6068646aba2b78bdc354c19a56b553f7d658f81a5  Additions/Tables.lean
969bdbce3852ee6b28a3e26e19194edd7bc707f8162b026412b819bb6497090f  Challenge.lean
b2eee497181585845a8de439f586f4ddf7ea3cf255fc25cd094f6666d649f37e  LocalField/Contour.lean
b953817a3542353ade5c86947a11a5e0e978383f759123fa20595ad2288f8dda  LocalField/Decoder.lean
70cc0445212985a8751399edfada85b2e323ebd7e77e01871854c2327d6a7ad7  LocalField/DigitSeries.lean
8c981098796086f3c2734a970addc74104bd29c5e374e8a26791ff747afb8bb4  LocalField/EffectiveTable.lean
8f5153a2731d11ab98e1f70c583d5dc5aa6726db0968b0111d2754fb914402fc  LocalField/Fields.lean
ed672749b388db61c66e323d3a8b5da8d6037e3ce4e02551eec741c31e30aaa5  LocalField/Interpolation.lean
2f1ee11f40e3837cb6df9dc65b72bf185b80e6002f9091be215e1cfa62fa67a9  LocalField/Material.lean
695e9756be0de0c099c8af9f51bc73a225cc647fbc46dba419415172e50c8142  LocalField/Queries.lean
de386fce5117bd2c8faf088b69e9ea01722379bbc75bff9b9fbff8f24ff0c73f  LocalField/Rational.lean
fa5f445a38720fef22cc31cdd6904cabe7d5824c80aab087c34382c2f012238d  LocalField/Readout.lean
ffa8cab4bb554ef68ac6f539d07e7a862ab12e90955ffc9f7992e21219a3503a  LocalField/StationMachine.lean
773655b97b9c82138573717a34f463af26564b418b05178dc76c0c41dcff4cb7  LocalField/TapeCompiler.lean
03efe0e3c4d37fbae38c87b8de8cab22e6e08112c248a7b26bc1d31a2152be8d  LocalField/TapeUniversality.lean
dee049ef7e9cefc2d2823f731f4ff94f70a91397eba0a7d34a84fb9655ea70a9  README.md
7b7af7a3f68506076baa6ee1bba92e5827eb75d9e970843e9795d5f79ae8d36f  RobustGap/Analysis.lean
075ca9e2710c75926ad42622e34abb4f5a3b62f782c72c34b2300dc0608fb06a  RobustGap/C2.lean
6fd53b6db0d2b02a860fff2a509b011c9bd22ada9acb2d74042aac0afd2649ca  RobustGap/C3a.lean
1d33ea23623888ce96f9482455fd694d7cc1d38c76a67bfbf467feec9b1eba0e  RobustGap/C3b.lean
3770e85e8e48c9c5070bfe80d34d130d1680f4e6779159322494784614e0d914  RobustGap/Comp.lean
acf9d7c5f2b399cb76d7430844ebc010ff7ad00aca88ddf08e7db827245d614e  RobustGap/Defs.lean
4ca8a844839885f7301b35e33ad09190377d5e522798af2b4d41e25f1ae0cde4  RobustGap/DefsC3a.lean
7d3b85c8efa173164ddc6f1380e8c38d90ccb0bc538c4792173216715677646c  RobustGap/DefsC3b.lean
88c974b1c3de2391f5a0f6ecabd3366b8bfd11a176c1dd04996802f4e28827b9  RobustGap/Diag.lean
deb15c5c2bc6978eb54e58a2a8c69269e7af008608fe4ce65341c95da3b6067b  RobustGap/FiniteControl.lean
3b895cf0623fb269b3c5dfaa9eb46510f690dd1dfa4f7f2837c29588898d6918  RobustGap/MemTest.lean
7cce9c4f84590ac5c19f041672fad8150e2bc60103ba2f810703c2e239206339  RobustGap/Membership.lean
c31020de36f5ee104c1f1311c788abea1dac11e4351136d898511eb1f5dfab14  RobustGap/RegMachine.lean
00a00403c39d1355b33d483af0a21980ffdf650dfa012c2ea8e9c36c04e1f65d  RobustGap/TwoCounter.lean
9c01054057602dc4768803b1ba19c963cb1a2fe737fd43a76aa63871bf301c6e  RobustGap/Universal.lean
7e61295e75d7dbdafdde4bea5277f015eace6c690930ec5b2371f580d4463d92  RobustGap/Witness.lean
8fd2de8d049c353e0ab38fb75c9a580a9b30c26b3cb5489fcd91c25da96fd386  SOURCE.sha256
974b5c0ba49cf4525dec40e1d4c54a9d688a673194609b64c28fa594916d4c23  STATEMENT-MISMATCHES.md
4d164c4db271f18103f7d3ecbee877af152702de565188d153a87644b145847f  comparator.json
b9b07ae6d5cd9881143d0e4b1f8a6fe860417bc99836d11b2e519cd614655ab9  lake-manifest.json
40a25b53bd9c617b831d3ab7582afd6cb7d0410edb535772122dca4e9f5dff12  lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean-toolchain
1920f06aeb015c57b29e7dacd257dc3874e4dbec2e20e8196dc6f323db005bb9  scripts/accept.sh
20daa6ad8f7b15ff2fc3eadcce4dafe17db0667903d2a82f921a10379dbfc6c2  scripts/audit.sh
11a36f7032ba4a8af716fbdc9a8364e3a066e71c216f71fb2a97656e596901d6  scripts/check_axioms.py
a82e8674a77120fe53cb8cba15e5456acb8c04de9b85c6a02bc96234bf215ff8  scripts/compare_exports.py
fc150a3e72e95f2da0ebd0897aa524b6f575e05b776ebb0b880e2761f54958b9  scripts/gate.sh
5913936f6cab942af3008830483159748dac3702f6a81097cbce4fdb9c9e3735  scripts/gated-bwrap.sh
412885b2881f4a895c2f85873bb5b41bff3d01e66b5bec6adef8a366dce0af17  scripts/gen_arithmetic.py
451527935c3a07764e52a923d9d978b3eb6eba9465d22492a5045c1906d6fdcb  scripts/gen_challenge.py
fab3daca902ac75a0119877c612cbd3d4adaf37918cf9a73e708b7028d35ac43  scripts/source_manifest.py
d3ace96e031dfa0a909aebbf9c6082ad394e300e43780205f9415a939b30100d  scripts/targets.txt
```
