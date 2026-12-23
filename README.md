# A Machine-Checked Three-Tier Hierarchy of Non-Separable 3D Geometric Dual Feasible Functions

Pure Lean `v4.36.0` / Mathlib `v4.36.0` formalization certifying both the inclusions and instance-wise strict separations of a three-tier hierarchy of real-valued 3D geometric Dual Feasible Functions (3D-DFFs) over $[0,1]^3$:

$$\mathrm{conv}(\mathrm{Sep}_{1\mathrm{D}}) \;\subsetneq\; \mathrm{Meas}_{3\mathrm{D}} \;\subsetneq\; \mathrm{DFF}_{3\mathrm{D}}.$$

The general validity predicate `Valid3DDFF` and the general asymmetric lifting theorem (`dk7_general_lifting_operator_valid`) establish **fixed-orientation** validity (bounding sums of scores evaluated on box dimensions as placed inside $[0,1]^3$). Lower bounds and strict separations for **$90^\circ$-rotatable** 3D Orthogonal Bin Packing follow from $S_3$-symmetry (`IsS3Sym`), proved explicitly for the symmetric witnesses `F_face`, `F_face24`, `Fstar`, and symmetric lifts `PhiGuarded s s s u u u`.

## Headline Theorems (`Challenge.lean` $\leftrightarrow$ `Solution.lean`)

All eight target theorems in namespace `NonSep3DDFF` are proved with zero `sorry` in `Solution`, zero `native_decide`, zero floating-point arithmetic, and standard axioms `[propext, Classical.choice, Quot.sound]` only:

1. **`NonSep3DDFF.dk7_hierarchy_inclusions`** — Proves the fixed-orientation inclusions $\mathrm{conv}(\mathrm{Sep}_{1\mathrm{D}}) \subseteq \mathrm{Meas}_{3\mathrm{D}} \subseteq \mathrm{DFF}_{3\mathrm{D}}$ via an explicit 1D greedy interval-peeling theorem applied coordinate-wise (`CubeMeasure.ofProdDFF`), and proves that every nonnegative box-dimension function $F : \mathrm{Box} \to \mathbb{R}_{\ge 0}$ dominated at every admissible placement $p$ in $[0,1]^3$ by the Borel open-box mass $(\mu(\mathrm{OpenBoxSet}\, p)).\mathrm{toReal}$ of a Borel measure $\mu$ on $\mathbb{R}^3$ with $\mu(\mathbb{R}^3) \le 1$ (`IsBorelMeasureInducedBy F μ`) is `CubeMeasure`-induced (`IsMeasureInducedBy F M`).
2. **`NonSep3DDFF.dk7_transfer_strict_threshold`** — Proves a superadditive continuous-to-discrete packing transfer theorem instantiated with $\varphi_M(w) = \max(0, \lceil M w \rceil - 1)$ from $[0,1]^3$ to $\{0,\dots,M-1\}^3$.
3. **`NonSep3DDFF.dk7_tier1_strict_sep_face`** — Proves that the $S_3$-symmetric discrete-measure witness $F_{\mathrm{face}}$ (induced by the 6-point octahedron measure `O6`, nonnegative weights summing to $1$) is a valid Tier-2 3D-DFF achieving $1/2$ vs.\ $\le 4/9$ (ratio $9/8$) on `I_face`, and $9/2$ vs.\ $\le 4$ for every `C` in `conv(Sep_1D)` (certifying $\ge 5$ bins even under $90^\circ$ rotations via $S_3$-symmetry) on the 27-item slab instance `I_face_27`.
4. **`NonSep3DDFF.dk7_tier1_strict_sep_face24`** — Proves that the $S_3$-symmetric 24-point discrete-measure witness $F_{\mathrm{face24}}$ (`O24`, nonnegative weights summing to $1$) achieves $1/2$ vs.\ $\le 27/64$ (ratio $32/27$) on `I_24`.
5. **`NonSep3DDFF.dk7_general_lifting_operator_valid`** — Proves fixed-orientation validity (`Valid3DDFF`, evaluated on placed dimensions) of the general real-valued asymmetric lifting operator `PhiGuarded s₁ s₂ s₃ u₁ u₂ u₃` for arbitrary thresholds $s_k \in (0, 1/2]$ and arbitrary 1D DFFs $u_1, u_2, u_3$ (with no monotonicity requirement).
6. **`NonSep3DDFF.dk7_symmetric_lifting_operator_s3`** — Proves unconditional $S_3$-symmetry (`IsS3Sym`) of symmetric lifts `PhiGuarded s s s u u u`, enabling $90^\circ$-rotatable bin-packing lower bounds for symmetric instances.
7. **`NonSep3DDFF.dk7_tier2_strict_sep_Istar`** — Proves that the $S_3$-symmetric witness $F^* = \mathrm{PhiGuarded}\,(1/3)\,(1/3)\,(1/3)\,u_{1/3}\,u_{1/3}\,u_{1/3}$ is a valid 3D-DFF scoring $5/2$ on the 5-item MPV-type instance `Istar` (certifying $\mathrm{OPT}_{\mathrm{fix}} = \mathrm{OPT}_{\mathrm{rot}} = 3$, matched by an explicit 3-bin fixed packing), while every finite convex combination in $\mathrm{conv}(\mathrm{Sep}_{1\mathrm{D}})$ and every nonnegative box-dimension function $F : \mathrm{Box} \to \mathbb{R}_{\ge 0}$ bounded at every admissible placement $p$ in $[0,1]^3$ by `M.measureBox p` (`IsMeasureInducedBy F M`) or by $(\mu(\mathrm{OpenBoxSet}\, p)).\mathrm{toReal}$ for a Borel measure $\mu$ on $\mathbb{R}^3$ with $\mu(\mathbb{R}^3) \le 1$ (`IsBorelMeasureInducedBy F μ`) has sum $\le 2$ on `Istar` (ratio $5/4$).
8. **`NonSep3DDFF.dk7_tier2_strict_gap_11_8_Istar712`** — Proves on the 33-item instance `Istar712` that the $S_3$-symmetric witness $F^*$ scores $33/2$ (certifying $\ge 17$ bins for every $90^\circ$-rotatable packing, matched by an explicit 17-bin fixed packing), while every finite convex combination in $\mathrm{conv}(\mathrm{Sep}_{1\mathrm{D}})$ and every nonnegative box-dimension function $F : \mathrm{Box} \to \mathbb{R}_{\ge 0}$ bounded at every admissible placement $p$ in $[0,1]^3$ by `M.measureBox p` (`IsMeasureInducedBy F M`) or by $(\mu(\mathrm{OpenBoxSet}\, p)).\mathrm{toReal}$ for a Borel measure $\mu$ on $\mathbb{R}^3$ with $\mu(\mathbb{R}^3) \le 1$ (`IsBorelMeasureInducedBy F μ`) has sum $\le 12$ on `Istar712` (exact separation ratio $11/8 = 1.375$), certified via an explicit 14-box fractional packing.

## Repository Layout

- `Challenge.lean` — Standalone Mathlib-only specification (shared definitions + 8 `sorry` target stubs).
- `Solution.lean` — Verified solution entry point proving all 8 target theorems without importing `Challenge.lean`.
- `NonSep3DDFF.lean` — Top-level library module re-exporting the 7 submodules.
- `NonSep3DDFF/Spec.lean` — Shared definitions matching `Challenge.lean` verbatim.
- `NonSep3DDFF/Defs.lean` — Fixed-orientation and $S_3$-symmetric rotatable bin-count lower-bound lemmas, discrete `PointMeasure` (nonnegative weights summing to $\le 1$), and Borel sub-probability bridge (`CubeMeasure.ofBorelMeasure`).
- `NonSep3DDFF/Transfer.lean` — Superadditive continuous-to-discrete rounding transfer theorem (`phiStrict`, `phiFloor`).
- `NonSep3DDFF/VoxelMeasure.lean` — Tier 1 $\subsetneq$ Tier 2 $S_3$-symmetric witnesses `F_face` (`O6`) and `F_face24` (`O24`).
- `NonSep3DDFF/LiftingOperator.lean` — General asymmetric fixed-orientation lifting operator `PhiGuarded`, $S_3$-symmetry for equal thresholds/inputs, and canonical symmetric witness `Fstar`.
- `NonSep3DDFF/StrictDominance.lean` — Tier 2 $\subsetneq$ Tier 3 separations on `Istar` ($5/4$) and `Istar712` ($11/8$) with explicit optimal packings and 14-box fractional packing certificate.
- `NonSep3DDFF/Hierarchy.lean` — Constructive 1D greedy interval-peeling theorem and `CubeMeasure.ofProdDFF` proving $\mathrm{conv}(\mathrm{Sep}_{1\mathrm{D}}) \subseteq \mathrm{Meas}_{3\mathrm{D}}$.
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `LICENSE`, `SHA256SUMS.txt` — Build, Palomar Registry metadata, license (`Apache-2.0`), and SHA-256 manifest.

## Build & Verification

```bash
lake exe cache get
lake --wfail build Solution
lake --wfail build
```

The companion 16-page deterministic PDF paper (`nonsep_3d_dff_dk7.pdf`), full verification archive (including 8-gate multi-kernel receipts for `leanchecker --fresh`, `nanoda_bin`, `con-ron --verified`, and `lake comparator`), and standalone Python/Z3/HiGHS 900-instance MPV benchmark are distributed in the GitHub Release and Zenodo archive.

## License

Released under the [Apache-2.0](LICENSE) license.
