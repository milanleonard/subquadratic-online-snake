import SnakeProof.GridMaster
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.PushNeg
import Mathlib.Tactic.Ring

/-!
# SnakeProof.Bounds

Mathlib4-assisted deterministic geometry, combinatorics, and analysis theorems backing
Sections 3 and 5 of *Breaking the Quadratic Barrier in Online Snake*:

1. **Deterministic Chebyshev-`k` Envelope (Lemma 3.1):**
   - `chebyshevEnvelope_ribConvex`: proves on the concrete `m × m` block grid
     `masterRibTree m margin h` that the Chebyshev-`k` envelope
     `B_∞(T_core, k) ∪ C_corn ∪ ⋃_{r < k} B_∞(R_r, k - 1 - r)` is `RibConvex` for every
     valid `m, margin` and every sequence of core-hitting raid targets `a_1, ..., a_k`.
   - `chebyshevEnvelope_card_bound` & `chebyshevEnvelope_card_real`: proves the exact
     block-count bound
     `|Û_k| ≤ (6k + 3)m + 4μ² + 12k² + 6k + k²·⌊m/2⌋ + (4/3)k³`.

2. **Upward-Step Dilation Injection for Launch Advances (Lemma 3.3(b)):**
   - `upward_steps_dilation_step`: for `g(i) := max(h(i-1), h(i), h(i+1))`, proves
     `g(i+1) > g(i) → h(i+2) > h(i+1)`.
   - `upward_steps_raid_bound` & `upward_steps_after_k_raids`: proves that one raid
     (wall-follow dilation on `[a, b]` plus optional spur raise at `b + 1`) adds at most
     `2` upward steps globally, yielding `≤ 2k + 4` upward steps after `k` raids.

3. **`T_rescue` Exponential Tail Bound (Theorem 3.4, Part 3):**
   - `rescue_tail_log_bound` & `rescue_tail_exp_bound`: proves in `ℝ` that for `f₀ ≥ 25`,
     `q ≥ 1`, `10 * (f₀ - q) ≤ f₀`, and `0 ≤ c₀ ≤ f₀ - q + 1`,
     `∏_{r=0}^{q-1} (1 - c₀ / (f₀ - r)) ≤ exp(-c₀ · log((f₀ + 1)/(f₀/10 + 1))) ≤ exp(-2 c₀)`.

4. **Unconditional `Ω(N^{3/2})` `L₁`-Ball Cardinality Bound (Theorem 5.1):**
   - `l1Ball_card`: proves exact `Finset.card` of `{p ∈ ℤ² | ‖p - p₀‖₁ ≤ r}` equals
     `2r² + 2r + 1`.
   - `l1Ball_le_eighth`: proves for every `N ≥ 104` (hence every even `n ≥ 12`) and
     `r = ⌊√N / 5⌋`, `8 * (2r² + 2r + 1) ≤ N`.

5. **Concentric-Shell Mixed-Square Double Counting (Lemma 5.3):**
   - `dilated3Q_cover_card`: proves every cell `p ∈ ℤ²` lies in exactly `9` concentric
     `3s × 3s` dilations `3Q_{a,b}`.
   - `ring3Q_subset_dilated3Q`, `ring3Q_disjoint`, `concentric_shell_mixed_bound`:
     proves that if every mixed square `q ∈ M` has `B` intersecting all `s` concentric
     rings `S_0, ..., S_{s-1} ⊆ 3Q_q`, then `s * |M| ≤ 9 * |B|`.
-/

namespace SnakeProof

open scoped BigOperators

/-! ## Section 1: Deterministic Chebyshev-`k` Envelope (Lemma 3.1) -/

/-- Chebyshev (`L_∞`) distance between two blocks on `GridBlock m`. -/
def chebyshevDist {m : Nat} (a b : GridBlock m) : Nat :=
  max (natDist a.1.val b.1.val) (natDist a.2.val b.2.val)

/-- The four `margin × margin` corner regions `C_corn` whose ribs miss `T_core`. -/
def C_corn (m margin : Nat) (b : GridBlock m) : Prop :=
  (b.1.val < margin ∨ m - 1 - margin < b.1.val) ∧
  (b.2.val < margin ∨ m - 1 - margin < b.2.val)

instance instDecidableCCorn (m margin : Nat) : DecidablePred (C_corn m margin) :=
  fun b => by unfold C_corn; infer_instance

/-- A core-hitting raid target `a` lies strictly outside `Gamma_outer`, `T_core`, and `C_corn`. -/
def CoreHittingTarget (m margin : Nat) (a : GridBlock m) : Prop :=
  ¬ Gamma_outer m a ∧ ¬ T_core m margin a ∧ ¬ C_corn m margin a

/--
Inward rib chain `R(a) = {a, ch(a), ...} \ T_core` for a block `a` on the `m × m` grid:
- Left bank (`a.col < cSpine`): same row, columns from `a.col` up to `cSpine - 1`.
- Right bank (`cTip < a.col`): same row, columns from `cTip + 1` up to `a.col`.
- Top bank (`cSpine ≤ a.col ≤ cTip`, `a.row < yMid m`): same col, rows from `a.row` up to
  `margin - 1` (on cap columns `cSpine, cTip`) or `yMid m - 1` (strictly between).
- Bottom bank (`cSpine ≤ a.col ≤ cTip`, `yMid m < a.row`): same col, rows from `yMid m + 1`
  (or `m - margin` on cap columns) up to `a.row`.
-/
def inwardChain (m margin : Nat) (a b : GridBlock m) : Prop :=
  ¬ T_core m margin b ∧
  if a.2.val < cSpine margin then
    b.1.val = a.1.val ∧ a.2.val ≤ b.2.val ∧ b.2.val < cSpine margin
  else if cTip m margin < a.2.val then
    b.1.val = a.1.val ∧ cTip m margin < b.2.val ∧ b.2.val ≤ a.2.val
  else if a.1.val < yMid m then
    b.2.val = a.2.val ∧ a.1.val ≤ b.1.val ∧ b.1.val < yMid m
  else
    b.2.val = a.2.val ∧ yMid m < b.1.val ∧ b.1.val ≤ a.1.val

instance instDecidableInwardChain (m margin : Nat) (a : GridBlock m) :
    DecidablePred (inwardChain m margin a) :=
  fun b => by unfold inwardChain; infer_instance

/-- Chebyshev `t`-ball around a block predicate `X` on `GridBlock m`. -/
def chebyshevBall {m : Nat} (X : BlockSet (GridBlock m)) (t : Nat) (b : GridBlock m) : Prop :=
  ∃ x : GridBlock m, X x ∧ chebyshevDist b x ≤ t

instance instDecidableChebyshevBall {m : Nat} (X : BlockSet (GridBlock m))
    [DecidablePred X] (t : Nat) : DecidablePred (chebyshevBall X t) :=
  fun b => by unfold chebyshevBall; infer_instance

/--
The deterministic Chebyshev-`k` envelope `Û_k` of Lemma 3.1 for a list/tuple of
`k` core-hitting raid targets `targets : Fin k → GridBlock m`:
`Û_k := B_∞(T_core, k) ∪ C_corn ∪ ⋃_{r : Fin k} B_∞(R(targets r), k - 1 - r)`.
-/
def chebyshevEnvelope (m margin k : Nat) (targets : Fin k → GridBlock m)
    (b : GridBlock m) : Prop :=
  chebyshevBall (T_core m margin) k b ∨
  C_corn m margin b ∨
  ∃ r : Fin k, chebyshevBall (inwardChain m margin (targets r)) (k - 1 - r.val) b

instance instDecidableChebyshevEnvelope (m margin k : Nat) (targets : Fin k → GridBlock m) :
    DecidablePred (chebyshevEnvelope m margin k targets) :=
  fun b => by unfold chebyshevEnvelope; infer_instance

/-- `C_corn` is itself `RibConvex` on `masterRibTree m margin h`. -/
theorem cCorn_ribConvex {m margin : Nat} (h : ValidMasterParams m margin) :
    (masterRibTree m margin h).RibConvex (C_corn m margin) := by
  intro b b' hbCorn hbNotCore hPar
  have hbnd := layout_bounds h
  rcases b' with ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩
  change (masterRibParentDir m margin h (⟨r', hr'⟩, ⟨c', hc'⟩)).map Prod.fst = some b at hPar
  unfold masterRibParentDir at hPar
  by_cases hOut' : Gamma_outer m (⟨r', hr'⟩, ⟨c', hc'⟩)
  · rw [dif_pos hOut'] at hPar; nomatch hPar
  · rw [dif_neg hOut'] at hPar
    by_cases hCore' : T_core m margin (⟨r', hr'⟩, ⟨c', hc'⟩)
    · have hBr := (master_unique_bridge_edge h (⟨r', hr'⟩, ⟨c', hc'⟩) b hCore' (by
        change (masterRibParentDir m margin h _).map Prod.fst = some b
        unfold masterRibParentDir
        rw [dif_neg hOut']
        exact hPar)).mp hbNotCore
      rcases hBr with ⟨_, rfl⟩
      unfold C_corn coreBridgeOuter at hbCorn
      dsimp only at hbCorn
      omega
    · rw [dif_neg hCore'] at hPar
      by_cases hLeft : c' < cSpine margin
      · rw [if_pos hLeft] at hPar
        injection hPar with hp
        subst hp
        unfold C_corn at hbCorn ⊢
        unfold cSpine at hLeft
        dsimp only at hbCorn ⊢
        exact ⟨hbCorn.1, Or.inl hLeft⟩
      · rw [if_neg hLeft] at hPar
        by_cases hRight : cTip m margin < c'
        · rw [if_pos hRight] at hPar
          injection hPar with hp
          subst hp
          unfold C_corn at hbCorn ⊢
          unfold cTip at hRight
          dsimp only at hbCorn ⊢
          exact ⟨hbCorn.1, Or.inr hRight⟩
        · rw [if_neg hRight] at hPar
          by_cases hTop : r' < yMid m
          · rw [if_pos hTop] at hPar
            injection hPar with hp
            subst hp
            unfold C_corn at hbCorn
            unfold cSpine at hLeft
            unfold cTip at hRight
            dsimp only at hbCorn
            omega
          · rw [if_neg hTop] at hPar
            injection hPar with hp
            subst hp
            unfold C_corn at hbCorn
            unfold cSpine at hLeft
            unfold cTip at hRight
            dsimp only at hbCorn
            omega

private lemma inwardChain_left_step {m margin : Nat} (h : ValidMasterParams m margin)
    {a : GridBlock m} (ha : CoreHittingTarget m margin a)
    {rx cx : Nat} {hrx : rx < m} {hcx : cx < m}
    (hxChain : inwardChain m margin a (⟨rx, hrx⟩, ⟨cx, hcx⟩))
    (hcxL : cx < cSpine margin) :
    margin ≤ rx ∧ rx ≤ m - 1 - margin ∧
    (T_core m margin (⟨rx, hrx⟩, ⟨cx + 1, by have := layout_bounds h; unfold cSpine at hcxL; omega⟩) ∨
     inwardChain m margin a (⟨rx, hrx⟩, ⟨cx + 1, by have := layout_bounds h; unfold cSpine at hcxL; omega⟩)) := by
  have hbnd := layout_bounds h
  rcases ha with ⟨_, _, haNotCorn⟩
  rcases hxChain with ⟨_, hxBody⟩
  unfold C_corn at haNotCorn
  unfold cSpine cTip at *
  by_cases haL : a.2.val < margin
  · rw [if_pos haL] at hxBody; dsimp only at hxBody
    have hrx_band : margin ≤ rx ∧ rx ≤ m - 1 - margin := by omega
    refine ⟨hrx_band.1, hrx_band.2, ?_⟩
    by_cases hstepCore : T_core m margin (⟨rx, hrx⟩, ⟨cx + 1, by omega⟩)
    · exact Or.inl hstepCore
    · right; refine ⟨hstepCore, ?_⟩
      unfold cSpine; rw [if_pos haL]; dsimp only
      have hne : cx + 1 ≠ margin := by
        intro heq; apply hstepCore; right; dsimp only
        unfold cSpine; exact ⟨Or.inl heq, hrx_band.1, hrx_band.2⟩
      omega
  · rw [if_neg haL] at hxBody
    by_cases haR : m - 1 - margin < a.2.val
    · rw [if_pos haR] at hxBody; dsimp only at hxBody; omega
    · rw [if_neg haR] at hxBody
      by_cases haT : a.1.val < yMid m
      · rw [if_pos haT] at hxBody; dsimp only at hxBody; omega
      · rw [if_neg haT] at hxBody; dsimp only at hxBody; omega

private lemma inwardChain_right_step {m margin : Nat} (h : ValidMasterParams m margin)
    {a : GridBlock m} (ha : CoreHittingTarget m margin a)
    {rx cx : Nat} {hrx : rx < m} {hcx : cx < m}
    (hxChain : inwardChain m margin a (⟨rx, hrx⟩, ⟨cx, hcx⟩))
    (hcxR : cTip m margin < cx) :
    margin ≤ rx ∧ rx ≤ m - 1 - margin ∧
    (T_core m margin (⟨rx, hrx⟩, ⟨cx - 1, by omega⟩) ∨
     inwardChain m margin a (⟨rx, hrx⟩, ⟨cx - 1, by omega⟩)) := by
  have hbnd := layout_bounds h
  rcases ha with ⟨_, _, haNotCorn⟩
  rcases hxChain with ⟨_, hxBody⟩
  unfold C_corn at haNotCorn
  unfold cSpine cTip at *
  by_cases haL : a.2.val < margin
  · rw [if_pos haL] at hxBody; dsimp only at hxBody; omega
  · rw [if_neg haL] at hxBody
    by_cases haR : m - 1 - margin < a.2.val
    · rw [if_pos haR] at hxBody; dsimp only at hxBody
      have hrx_band : margin ≤ rx ∧ rx ≤ m - 1 - margin := by omega
      refine ⟨hrx_band.1, hrx_band.2, ?_⟩
      by_cases hstepCore : T_core m margin (⟨rx, hrx⟩, ⟨cx - 1, by omega⟩)
      · exact Or.inl hstepCore
      · right; refine ⟨hstepCore, ?_⟩
        unfold cSpine cTip; rw [if_neg haL, if_pos haR]; dsimp only
        have hne : cx - 1 ≠ m - 1 - margin := by
          intro heq; apply hstepCore; right; dsimp only
          unfold cTip; exact ⟨Or.inr heq, hrx_band.1, hrx_band.2⟩
        omega
    · rw [if_neg haR] at hxBody
      by_cases haT : a.1.val < yMid m
      · rw [if_pos haT] at hxBody; dsimp only at hxBody; omega
      · rw [if_neg haT] at hxBody; dsimp only at hxBody; omega

private lemma inwardChain_top_step {m margin : Nat} (h : ValidMasterParams m margin)
    {a : GridBlock m}
    {rx cx : Nat} {hrx : rx < m} {hcx : cx < m}
    (hxChain : inwardChain m margin a (⟨rx, hrx⟩, ⟨cx, hcx⟩))
    (hcx1 : cSpine margin ≤ cx) (hcx2 : cx ≤ cTip m margin) (hrxT : rx < yMid m) :
    T_core m margin (⟨rx + 1, by have := layout_bounds h; omega⟩, ⟨cx, hcx⟩) ∨
    inwardChain m margin a (⟨rx + 1, by have := layout_bounds h; omega⟩, ⟨cx, hcx⟩) := by
  have hbnd := layout_bounds h
  rcases hxChain with ⟨_, hxBody⟩
  unfold cSpine cTip at *
  by_cases haL : a.2.val < margin
  · rw [if_pos haL] at hxBody; dsimp only at hxBody; omega
  · rw [if_neg haL] at hxBody
    by_cases haR : m - 1 - margin < a.2.val
    · rw [if_pos haR] at hxBody; dsimp only at hxBody; omega
    · rw [if_neg haR] at hxBody
      by_cases haT : a.1.val < yMid m
      · rw [if_pos haT] at hxBody; dsimp only at hxBody
        by_cases hstepCore : T_core m margin (⟨rx + 1, by omega⟩, ⟨cx, hcx⟩)
        · exact Or.inl hstepCore
        · right; refine ⟨hstepCore, ?_⟩
          unfold cSpine cTip; rw [if_neg haL, if_neg haR, if_pos haT]; dsimp only
          have hne : rx + 1 ≠ yMid m := by
            intro heq; apply hstepCore; left; dsimp only
            unfold cSpine cTip; exact ⟨heq, hcx1, hcx2⟩
          omega
      · rw [if_neg haT] at hxBody; dsimp only at hxBody; omega

private lemma inwardChain_bot_step {m margin : Nat} (h : ValidMasterParams m margin)
    {a : GridBlock m}
    {rx cx : Nat} {hrx : rx < m} {hcx : cx < m}
    (hxChain : inwardChain m margin a (⟨rx, hrx⟩, ⟨cx, hcx⟩))
    (hcx1 : cSpine margin ≤ cx) (hcx2 : cx ≤ cTip m margin) (hrxB : yMid m < rx) :
    T_core m margin (⟨rx - 1, by omega⟩, ⟨cx, hcx⟩) ∨
    inwardChain m margin a (⟨rx - 1, by omega⟩, ⟨cx, hcx⟩) := by
  have hbnd := layout_bounds h
  rcases hxChain with ⟨_, hxBody⟩
  unfold cSpine cTip at *
  by_cases haL : a.2.val < margin
  · rw [if_pos haL] at hxBody; dsimp only at hxBody; omega
  · rw [if_neg haL] at hxBody
    by_cases haR : m - 1 - margin < a.2.val
    · rw [if_pos haR] at hxBody; dsimp only at hxBody; omega
    · rw [if_neg haR] at hxBody
      by_cases haT : a.1.val < yMid m
      · rw [if_pos haT] at hxBody; dsimp only at hxBody; omega
      · rw [if_neg haT] at hxBody; dsimp only at hxBody
        by_cases hstepCore : T_core m margin (⟨rx - 1, by omega⟩, ⟨cx, hcx⟩)
        · exact Or.inl hstepCore
        · right; refine ⟨hstepCore, ?_⟩
          unfold cSpine cTip; rw [if_neg haL, if_neg haR, if_neg haT]; dsimp only
          have hne : rx - 1 ≠ yMid m := by
            intro heq; apply hstepCore; left; dsimp only
            unfold cSpine cTip; exact ⟨heq, hcx1, hcx2⟩
          omega

/--
**Lemma 3.1, Part 1 (`chebyshevEnvelope_ribConvex`)**:
On the concrete `m × m` master tree `masterRibTree m margin h`, the Chebyshev-`k`
envelope `chebyshevEnvelope m margin k targets` is `RibConvex` for every valid
`m, margin`, every `k : Nat`, and every sequence of core-hitting raid targets.
-/
theorem chebyshevEnvelope_ribConvex {m margin k : Nat} (h : ValidMasterParams m margin)
    (targets : Fin k → GridBlock m)
    (hTargets : ∀ r : Fin k, CoreHittingTarget m margin (targets r)) :
    (masterRibTree m margin h).RibConvex (chebyshevEnvelope m margin k targets) := by
  intro b b' hbEnv hbNotCore hPar
  have hbnd := layout_bounds h
  -- If `b' ∈ T_core`, then `b' ∈ B_∞(T_core, k) ⊆ Û_k` immediately.
  by_cases hCore' : T_core m margin b'
  · left
    exact ⟨b', hCore', by unfold chebyshevDist natDist; simp⟩
  -- Otherwise `b' ∉ T_core` and `b' ∉ Gamma_outer`.
  rcases hbEnv with hbCoreBall | hbCorn | ⟨idx, x, hxChain, hDist⟩
  · -- Case A: `b ∈ B_∞(T_core, k)` witnessed by `x ∈ T_core`.
    rcases hbCoreBall with ⟨x, hxCore, hDist⟩
    left
    rcases b' with ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩
    rcases x with ⟨⟨rx, hrx⟩, ⟨cx, hcx⟩⟩
    change (masterRibParentDir m margin h (⟨r', hr'⟩, ⟨c', hc'⟩)).map Prod.fst = some b at hPar
    unfold masterRibParentDir at hPar
    by_cases hOut' : Gamma_outer m (⟨r', hr'⟩, ⟨c', hc'⟩)
    · rw [dif_pos hOut'] at hPar; nomatch hPar
    · rw [dif_neg hOut', dif_neg hCore'] at hPar
      have hxColRange : cSpine margin ≤ cx ∧ cx ≤ cTip m margin := by
        unfold T_core at hxCore; dsimp only at hxCore; omega
      by_cases hLeft : c' < cSpine margin
      · rw [if_pos hLeft] at hPar; injection hPar with hp; subst hp
        refine ⟨(⟨rx, hrx⟩, ⟨cx, hcx⟩), hxCore, ?_⟩
        unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
      · rw [if_neg hLeft] at hPar
        by_cases hRight : cTip m margin < c'
        · rw [if_pos hRight] at hPar; injection hPar with hp; subst hp
          refine ⟨(⟨rx, hrx⟩, ⟨cx, hcx⟩), hxCore, ?_⟩
          unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
        · rw [if_neg hRight] at hPar
          by_cases hTop : r' < yMid m
          · rw [if_pos hTop] at hPar; injection hPar with hp; subst hp
            by_cases hrx_ge : r' ≤ rx
            · refine ⟨(⟨rx, hrx⟩, ⟨cx, hcx⟩), hxCore, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
            · -- `rx < r' < yMid m`, so `x` is on an upper T-cap and `(rx + 1, cx) ∈ T_core`.
              have hxCap : (cx = cSpine margin ∨ cx = cTip m margin) ∧ margin ≤ rx := by
                unfold T_core at hxCore; dsimp only at hxCore; omega
              have hx'Core : T_core m margin (⟨rx + 1, by omega⟩, ⟨cx, hcx⟩) := by
                right; dsimp only; exact ⟨hxCap.1, by omega, by omega⟩
              refine ⟨(⟨rx + 1, by omega⟩, ⟨cx, hcx⟩), hx'Core, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
          · rw [if_neg hTop] at hPar; injection hPar with hp; subst hp
            have hr'_gt : yMid m < r' := by
              unfold T_core at hCore'; dsimp only at hCore'; omega
            by_cases hrx_le : rx ≤ r'
            · refine ⟨(⟨rx, hrx⟩, ⟨cx, hcx⟩), hxCore, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
            · -- `yMid m < r' < rx`, so `x` is on a lower T-cap and `(rx - 1, cx) ∈ T_core`.
              have hxCap : (cx = cSpine margin ∨ cx = cTip m margin) ∧ rx ≤ m - 1 - margin := by
                unfold T_core at hxCore; dsimp only at hxCore; omega
              have hx'Core : T_core m margin (⟨rx - 1, by omega⟩, ⟨cx, hcx⟩) := by
                right; dsimp only; exact ⟨hxCap.1, by omega, by omega⟩
              refine ⟨(⟨rx - 1, by omega⟩, ⟨cx, hcx⟩), hx'Core, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
  · -- Case B: `b ∈ C_corn`.
    right; left
    exact cCorn_ribConvex h b b' hbCorn hbNotCore hPar
  · -- Case C: `b ∈ B_∞(R(targets idx), t)` where `t = k - 1 - idx.val ≤ k`.
    have ht_le_k : k - 1 - idx.val ≤ k := by omega
    have haTarget := hTargets idx
    rcases b' with ⟨⟨r', hr'⟩, ⟨c', hc'⟩⟩
    rcases x with ⟨⟨rx, hrx⟩, ⟨cx, hcx⟩⟩
    change (masterRibParentDir m margin h (⟨r', hr'⟩, ⟨c', hc'⟩)).map Prod.fst = some b at hPar
    unfold masterRibParentDir at hPar
    by_cases hOut' : Gamma_outer m (⟨r', hr'⟩, ⟨c', hc'⟩)
    · rw [dif_pos hOut'] at hPar; nomatch hPar
    · rw [dif_neg hOut', dif_neg hCore'] at hPar
      -- Case split on the rib bank of `b'` using the 4 factored `inwardChain_*_step` lemmas.
      by_cases hLeft : c' < cSpine margin
      · rw [if_pos hLeft] at hPar; injection hPar with hp; subst hp
        by_cases hcx_ge : c' ≤ cx
        · right; right; refine ⟨idx, (⟨rx, hrx⟩, ⟨cx, hcx⟩), hxChain, ?_⟩
          unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
        · have hcxL : cx < cSpine margin := by omega
          rcases (inwardChain_left_step h haTarget hxChain hcxL).2.2 with hCoreNext | hChainNext
          · left; refine ⟨(⟨rx, hrx⟩, ⟨cx + 1, by omega⟩), hCoreNext, ?_⟩
            unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
          · right; right; refine ⟨idx, (⟨rx, hrx⟩, ⟨cx + 1, by omega⟩), hChainNext, ?_⟩
            unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
      · rw [if_neg hLeft] at hPar
        by_cases hRight : cTip m margin < c'
        · rw [if_pos hRight] at hPar; injection hPar with hp; subst hp
          by_cases hcx_le : cx ≤ c'
          · right; right; refine ⟨idx, (⟨rx, hrx⟩, ⟨cx, hcx⟩), hxChain, ?_⟩
            unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
          · have hcxR : cTip m margin < cx := by omega
            rcases (inwardChain_right_step h haTarget hxChain hcxR).2.2 with hCoreNext | hChainNext
            · left; refine ⟨(⟨rx, hrx⟩, ⟨cx - 1, by omega⟩), hCoreNext, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
            · right; right; refine ⟨idx, (⟨rx, hrx⟩, ⟨cx - 1, by omega⟩), hChainNext, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
        · rw [if_neg hRight] at hPar
          by_cases hTop : r' < yMid m
          · rw [if_pos hTop] at hPar; injection hPar with hp; subst hp
            by_cases hrx_ge : r' ≤ rx
            · right; right; refine ⟨idx, (⟨rx, hrx⟩, ⟨cx, hcx⟩), hxChain, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
            · by_cases hcxL : cx < cSpine margin
              · have hrxB := inwardChain_left_step h haTarget hxChain hcxL
                have hzCore : T_core m margin (⟨r', hr'⟩, ⟨cSpine margin, by omega⟩) := by
                  right; dsimp only; exact ⟨Or.inl rfl, by omega, by omega⟩
                left; refine ⟨(⟨r', hr'⟩, ⟨cSpine margin, by omega⟩), hzCore, ?_⟩
                unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
              · by_cases hcxR : cTip m margin < cx
                · have hrxB := inwardChain_right_step h haTarget hxChain hcxR
                  have hzCore : T_core m margin (⟨r', hr'⟩, ⟨cTip m margin, by omega⟩) := by
                    right; dsimp only; exact ⟨Or.inr rfl, by omega, by omega⟩
                  left; refine ⟨(⟨r', hr'⟩, ⟨cTip m margin, by omega⟩), hzCore, ?_⟩
                  unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
                · rcases inwardChain_top_step h hxChain (by omega) (by omega) (by omega) with
                    hCoreNext | hChainNext
                  · left; refine ⟨(⟨rx + 1, by omega⟩, ⟨cx, hcx⟩), hCoreNext, ?_⟩
                    unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
                  · right; right; refine ⟨idx, (⟨rx + 1, by omega⟩, ⟨cx, hcx⟩), hChainNext, ?_⟩
                    unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
          · rw [if_neg hTop] at hPar; injection hPar with hp; subst hp
            have hr'_gt : yMid m < r' := by
              unfold T_core at hCore'; dsimp only at hCore'; omega
            by_cases hrx_le : rx ≤ r'
            · right; right; refine ⟨idx, (⟨rx, hrx⟩, ⟨cx, hcx⟩), hxChain, ?_⟩
              unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
            · by_cases hcxL : cx < cSpine margin
              · have hrxB := inwardChain_left_step h haTarget hxChain hcxL
                have hzCore : T_core m margin (⟨r', hr'⟩, ⟨cSpine margin, by omega⟩) := by
                  right; dsimp only; exact ⟨Or.inl rfl, by omega, by omega⟩
                left; refine ⟨(⟨r', hr'⟩, ⟨cSpine margin, by omega⟩), hzCore, ?_⟩
                unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
              · by_cases hcxR : cTip m margin < cx
                · have hrxB := inwardChain_right_step h haTarget hxChain hcxR
                  have hzCore : T_core m margin (⟨r', hr'⟩, ⟨cTip m margin, by omega⟩) := by
                    right; dsimp only; exact ⟨Or.inr rfl, by omega, by omega⟩
                  left; refine ⟨(⟨r', hr'⟩, ⟨cTip m margin, by omega⟩), hzCore, ?_⟩
                  unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
                · rcases inwardChain_bot_step h hxChain (by omega) (by omega) (by omega) with
                    hCoreNext | hChainNext
                  · left; refine ⟨(⟨rx - 1, by omega⟩, ⟨cx, hcx⟩), hCoreNext, ?_⟩
                    unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega
                  · right; right; refine ⟨idx, (⟨rx - 1, by omega⟩, ⟨cx, hcx⟩), hChainNext, ?_⟩
                    unfold chebyshevDist natDist at hDist ⊢; dsimp only at hDist ⊢; omega

/-! ### Cardinality Bound for the Chebyshev-`k` Envelope (Lemma 3.1, Part 2) -/

/-- Number of `x : Fin m` within `Nat` distance `t` of an interval `[lo, hi]` is at most
`(hi - lo + 1) + 2 * t`. -/
private lemma card_fin_interval_dilate (m lo hi t : Nat) (hlo : lo ≤ hi) :
    (Finset.univ.filter (fun x : Fin m => lo ≤ x.val + t ∧ x.val ≤ hi + t)).card ≤
      (hi - lo + 1) + 2 * t := by
  have hsub :
      (Finset.univ.filter (fun x : Fin m => lo ≤ x.val + t ∧ x.val ≤ hi + t)).image Fin.val ⊆
        Finset.Icc (lo - t) (hi + t) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_Icc]
    omega
  have hcard1 :
      (Finset.univ.filter (fun x : Fin m => lo ≤ x.val + t ∧ x.val ≤ hi + t)).card =
      ((Finset.univ.filter (fun x : Fin m => lo ≤ x.val + t ∧ x.val ≤ hi + t)).image Fin.val).card :=
    (Finset.card_image_of_injective _ Fin.val_injective).symm
  rw [hcard1]
  calc
    ((Finset.univ.filter (fun x : Fin m => lo ≤ x.val + t ∧ x.val ≤ hi + t)).image Fin.val).card
      ≤ (Finset.Icc (lo - t) (hi + t)).card := Finset.card_le_card hsub
    _ = hi + t + 1 - (lo - t) := Nat.card_Icc (lo - t) (hi + t)
    _ ≤ (hi - lo + 1) + 2 * t := by omega

private lemma card_fin_point_dilate (m p t : Nat) :
    (Finset.univ.filter (fun x : Fin m => natDist x.val p ≤ t)).card ≤ 2 * t + 1 := by
  have hle := card_fin_interval_dilate m p p t (Nat.le_refl p)
  have hsub :
      Finset.univ.filter (fun x : Fin m => natDist x.val p ≤ t) ⊆
      Finset.univ.filter (fun x : Fin m => p ≤ x.val + t ∧ x.val ≤ p + t) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    unfold natDist at hx
    exact ⟨Finset.mem_univ _, by omega⟩
  calc
    (Finset.univ.filter (fun x : Fin m => natDist x.val p ≤ t)).card
      ≤ (Finset.univ.filter (fun x : Fin m => p ≤ x.val + t ∧ x.val ≤ p + t)).card :=
        Finset.card_le_card hsub
    _ ≤ (p - p + 1) + 2 * t := hle
    _ = 2 * t + 1 := by omega

/-- Chebyshev `t`-ball of any horizontal segment `r = r₀, lo ≤ c ≤ hi` has size
`≤ (2t + 1) * ((hi - lo + 1) + 2t)`. -/
private lemma card_chebyshev_horiz_seg (m r₀ lo hi t : Nat) (hlo : lo ≤ hi) :
    (Finset.univ.filter (fun b : GridBlock m =>
      natDist b.1.val r₀ ≤ t ∧ lo ≤ b.2.val + t ∧ b.2.val ≤ hi + t)).card ≤
      (2 * t + 1) * ((hi - lo + 1) + 2 * t) := by
  have hsub :
      Finset.univ.filter (fun b : GridBlock m =>
        natDist b.1.val r₀ ≤ t ∧ lo ≤ b.2.val + t ∧ b.2.val ≤ hi + t) ⊆
      (Finset.univ.filter (fun r : Fin m => natDist r.val r₀ ≤ t)) ×ˢ
      (Finset.univ.filter (fun c : Fin m => lo ≤ c.val + t ∧ c.val ≤ hi + t)) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hb.2.1⟩, ⟨Finset.mem_univ _, hb.2.2⟩⟩
  calc
    _ ≤ ((Finset.univ.filter (fun r : Fin m => natDist r.val r₀ ≤ t)) ×ˢ
         (Finset.univ.filter (fun c : Fin m => lo ≤ c.val + t ∧ c.val ≤ hi + t))).card :=
        Finset.card_le_card hsub
    _ = (Finset.univ.filter (fun r : Fin m => natDist r.val r₀ ≤ t)).card *
        (Finset.univ.filter (fun c : Fin m => lo ≤ c.val + t ∧ c.val ≤ hi + t)).card :=
        Finset.card_product _ _
    _ ≤ (2 * t + 1) * ((hi - lo + 1) + 2 * t) :=
        Nat.mul_le_mul (card_fin_point_dilate m r₀ t) (card_fin_interval_dilate m lo hi t hlo)

/-- Chebyshev `t`-ball of any vertical segment `c = c₀, lo ≤ r ≤ hi` has size
`≤ (2t + 1) * ((hi - lo + 1) + 2t)`. -/
private lemma card_chebyshev_vert_seg (m c₀ lo hi t : Nat) (hlo : lo ≤ hi) :
    (Finset.univ.filter (fun b : GridBlock m =>
      lo ≤ b.1.val + t ∧ b.1.val ≤ hi + t ∧ natDist b.2.val c₀ ≤ t)).card ≤
      (2 * t + 1) * ((hi - lo + 1) + 2 * t) := by
  have hsub :
      Finset.univ.filter (fun b : GridBlock m =>
        lo ≤ b.1.val + t ∧ b.1.val ≤ hi + t ∧ natDist b.2.val c₀ ≤ t) ⊆
      (Finset.univ.filter (fun r : Fin m => lo ≤ r.val + t ∧ r.val ≤ hi + t)) ×ˢ
      (Finset.univ.filter (fun c : Fin m => natDist c.val c₀ ≤ t)) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hb.2.1, hb.2.2.1⟩, ⟨Finset.mem_univ _, hb.2.2.2⟩⟩
  calc
    _ ≤ ((Finset.univ.filter (fun r : Fin m => lo ≤ r.val + t ∧ r.val ≤ hi + t)) ×ˢ
         (Finset.univ.filter (fun c : Fin m => natDist c.val c₀ ≤ t))).card :=
        Finset.card_le_card hsub
    _ = (Finset.univ.filter (fun r : Fin m => lo ≤ r.val + t ∧ r.val ≤ hi + t)).card *
        (Finset.univ.filter (fun c : Fin m => natDist c.val c₀ ≤ t)).card :=
        Finset.card_product _ _
    _ ≤ ((hi - lo + 1) + 2 * t) * (2 * t + 1) :=
        Nat.mul_le_mul (card_fin_interval_dilate m lo hi t hlo) (card_fin_point_dilate m c₀ t)
    _ = (2 * t + 1) * ((hi - lo + 1) + 2 * t) := Nat.mul_comm _ _

/-- `|C_corn| ≤ 4 * margin²`. -/
theorem card_cCorn_le (m margin : Nat) :
    (Finset.univ.filter (C_corn m margin)).card ≤ 4 * margin ^ 2 := by
  have hSide : (Finset.univ.filter (fun x : Fin m =>
      x.val < margin ∨ m - 1 - margin < x.val)).card ≤ 2 * margin := by
    have hsub :
        Finset.univ.filter (fun x : Fin m => x.val < margin ∨ m - 1 - margin < x.val) ⊆
        (Finset.univ.filter (fun x : Fin m => x.val < margin)) ∪
        (Finset.univ.filter (fun x : Fin m => m - 1 - margin < x.val)) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hx.2 with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, h2⟩
    have h1 : (Finset.univ.filter (fun x : Fin m => x.val < margin)).card ≤ margin := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      calc
        _ ≤ (Finset.range margin).card := Finset.card_le_card (by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
            rw [Finset.mem_filter] at hx
            exact Finset.mem_range.mpr hx.2)
        _ = margin := Finset.card_range margin
    have h2 : (Finset.univ.filter (fun x : Fin m => m - 1 - margin < x.val)).card ≤ margin := by
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      calc
        _ ≤ (Finset.Ico (m - margin) m).card := Finset.card_le_card (by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
            rw [Finset.mem_filter] at hx
            rw [Finset.mem_Ico]
            exact ⟨by omega, x.isLt⟩)
        _ = m - (m - margin) := Nat.card_Ico (m - margin) m
        _ ≤ margin := by omega
    calc
      _ ≤ ((Finset.univ.filter (fun x : Fin m => x.val < margin)) ∪
           (Finset.univ.filter (fun x : Fin m => m - 1 - margin < x.val))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (fun x : Fin m => x.val < margin)).card +
          (Finset.univ.filter (fun x : Fin m => m - 1 - margin < x.val)).card :=
          Finset.card_union_le _ _
      _ ≤ margin + margin := Nat.add_le_add h1 h2
      _ = 2 * margin := by omega
  have hProd :
      Finset.univ.filter (C_corn m margin) ⊆
      (Finset.univ.filter (fun r : Fin m => r.val < margin ∨ m - 1 - margin < r.val)) ×ˢ
      (Finset.univ.filter (fun c : Fin m => c.val < margin ∨ m - 1 - margin < c.val)) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, hb.2.1⟩, ⟨Finset.mem_univ _, hb.2.2⟩⟩
  calc
    _ ≤ ((Finset.univ.filter (fun r : Fin m => r.val < margin ∨ m - 1 - margin < r.val)) ×ˢ
         (Finset.univ.filter (fun c : Fin m => c.val < margin ∨ m - 1 - margin < c.val))).card :=
        Finset.card_le_card hProd
    _ = _ * _ := Finset.card_product _ _
    _ ≤ (2 * margin) * (2 * margin) := Nat.mul_le_mul hSide hSide
    _ = 4 * margin ^ 2 := by ring

/-- `|B_∞(T_core, k)| ≤ 3 * (2k + 1) * (m + 2k) = (6k + 3)m + 12k² + 6k`. -/
theorem card_chebyshevBall_core_le {m margin : Nat} (h : ValidMasterParams m margin) (k : Nat) :
    (Finset.univ.filter (chebyshevBall (T_core m margin) k)).card ≤
      (6 * k + 3) * m + 12 * k ^ 2 + 6 * k := by
  have hbnd := layout_bounds h
  let Sbar := Finset.univ.filter (fun b : GridBlock m =>
    natDist b.1.val (yMid m) ≤ k ∧ cSpine margin ≤ b.2.val + k ∧ b.2.val ≤ cTip m margin + k)
  let ScapL := Finset.univ.filter (fun b : GridBlock m =>
    margin ≤ b.1.val + k ∧ b.1.val ≤ (m - 1 - margin) + k ∧ natDist b.2.val (cSpine margin) ≤ k)
  let ScapR := Finset.univ.filter (fun b : GridBlock m =>
    margin ≤ b.1.val + k ∧ b.1.val ≤ (m - 1 - margin) + k ∧ natDist b.2.val (cTip m margin) ≤ k)
  have hsub :
      Finset.univ.filter (chebyshevBall (T_core m margin) k) ⊆ Sbar ∪ (ScapL ∪ ScapR) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rcases hb.2 with ⟨x, hxCore, hDist⟩
    unfold chebyshevDist natDist at hDist
    have hDist1 : natDist b.1.val x.1.val ≤ k := le_trans (le_max_left _ _) hDist
    have hDist2 : natDist b.2.val x.2.val ≤ k := le_trans (le_max_right _ _) hDist
    unfold natDist at hDist1 hDist2
    rcases hxCore with ⟨hxR, hxC1, hxC2⟩ | ⟨hxC | hxC, hxR1, hxR2⟩
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · unfold natDist; omega
      · omega
      · omega
    · apply Finset.mem_union_right; apply Finset.mem_union_left
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · omega
      · omega
      · unfold natDist; omega
    · apply Finset.mem_union_right; apply Finset.mem_union_right
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · omega
      · omega
      · unfold natDist; omega
  have hBar : Sbar.card ≤ (2 * k + 1) * (m + 2 * k) := by
    have h1 := card_chebyshev_horiz_seg m (yMid m) (cSpine margin) (cTip m margin) k (by omega)
    have hlen : cTip m margin - cSpine margin + 1 + 2 * k ≤ m + 2 * k := by omega
    exact le_trans h1 (Nat.mul_le_mul_left _ hlen)
  have hCapL : ScapL.card ≤ (2 * k + 1) * (m + 2 * k) := by
    have h1 := card_chebyshev_vert_seg m (cSpine margin) margin (m - 1 - margin) k (by omega)
    have hlen : (m - 1 - margin) - margin + 1 + 2 * k ≤ m + 2 * k := by omega
    exact le_trans h1 (Nat.mul_le_mul_left _ hlen)
  have hCapR : ScapR.card ≤ (2 * k + 1) * (m + 2 * k) := by
    have h1 := card_chebyshev_vert_seg m (cTip m margin) margin (m - 1 - margin) k (by omega)
    have hlen : (m - 1 - margin) - margin + 1 + 2 * k ≤ m + 2 * k := by omega
    exact le_trans h1 (Nat.mul_le_mul_left _ hlen)
  calc
    _ ≤ (Sbar ∪ (ScapL ∪ ScapR)).card := Finset.card_le_card hsub
    _ ≤ Sbar.card + (ScapL ∪ ScapR).card := Finset.card_union_le _ _
    _ ≤ Sbar.card + (ScapL.card + ScapR.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ (2 * k + 1) * (m + 2 * k) + ((2 * k + 1) * (m + 2 * k) + (2 * k + 1) * (m + 2 * k)) :=
        Nat.add_le_add hBar (Nat.add_le_add hCapL hCapR)
    _ = (6 * k + 3) * m + 12 * k ^ 2 + 6 * k := by ring

/-- `|B_∞(R(a), t)| ≤ (2t + 1) * (m / 2 + 2t)` for every core-hitting target `a`. -/
theorem card_chebyshevBall_inwardChain_le {m margin : Nat} (h : ValidMasterParams m margin)
    {a : GridBlock m} (ha : CoreHittingTarget m margin a) (t : Nat) :
    (Finset.univ.filter (chebyshevBall (inwardChain m margin a) t)).card ≤
      (2 * t + 1) * (m / 2 + 2 * t) := by
  have hbnd := layout_bounds h
  rcases ha with ⟨haNotOut, haNotCore, _⟩
  have haRowPos : 0 < a.1.val ∧ a.1.val < m - 1 := by
    unfold Gamma_outer at haNotOut; omega
  have haColPos : 0 < a.2.val ∧ a.2.val < m - 1 := by
    unfold Gamma_outer at haNotOut; omega
  by_cases haL : a.2.val < cSpine margin
  · have hsub :
        Finset.univ.filter (chebyshevBall (inwardChain m margin a) t) ⊆
        Finset.univ.filter (fun b : GridBlock m =>
          natDist b.1.val a.1.val ≤ t ∧ a.2.val ≤ b.2.val + t ∧
            b.2.val ≤ (cSpine margin - 1) + t) := by
      intro b hb; rw [Finset.mem_filter] at hb ⊢
      rcases hb.2 with ⟨x, ⟨_, hxB⟩, hDist⟩
      rw [if_pos haL] at hxB
      have hD1 : natDist b.1.val x.1.val ≤ t := le_trans (le_max_left _ _) hDist
      have hD2 : natDist b.2.val x.2.val ≤ t := le_trans (le_max_right _ _) hDist
      unfold natDist at hD1 hD2 ⊢
      exact ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
    have h1 := card_chebyshev_horiz_seg m a.1.val a.2.val (cSpine margin - 1) t (by omega)
    have hlen : (cSpine margin - 1) - a.2.val + 1 + 2 * t ≤ m / 2 + 2 * t := by
      unfold cSpine yMid at *; omega
    exact le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.mul_le_mul_left _ hlen))
  · by_cases haR : cTip m margin < a.2.val
    · have hsub :
          Finset.univ.filter (chebyshevBall (inwardChain m margin a) t) ⊆
          Finset.univ.filter (fun b : GridBlock m =>
            natDist b.1.val a.1.val ≤ t ∧ (cTip m margin + 1) ≤ b.2.val + t ∧
              b.2.val ≤ a.2.val + t) := by
        intro b hb; rw [Finset.mem_filter] at hb ⊢
        rcases hb.2 with ⟨x, ⟨_, hxB⟩, hDist⟩
        rw [if_neg haL, if_pos haR] at hxB
        have hD1 : natDist b.1.val x.1.val ≤ t := le_trans (le_max_left _ _) hDist
        have hD2 : natDist b.2.val x.2.val ≤ t := le_trans (le_max_right _ _) hDist
        unfold natDist at hD1 hD2 ⊢
        exact ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
      have h1 := card_chebyshev_horiz_seg m a.1.val (cTip m margin + 1) a.2.val t (by omega)
      have hlen : a.2.val - (cTip m margin + 1) + 1 + 2 * t ≤ m / 2 + 2 * t := by
        unfold cTip yMid at *; omega
      exact le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.mul_le_mul_left _ hlen))
    · by_cases haT : a.1.val < yMid m
      · have hsub :
            Finset.univ.filter (chebyshevBall (inwardChain m margin a) t) ⊆
            Finset.univ.filter (fun b : GridBlock m =>
              a.1.val ≤ b.1.val + t ∧ b.1.val ≤ (yMid m - 1) + t ∧
                natDist b.2.val a.2.val ≤ t) := by
          intro b hb; rw [Finset.mem_filter] at hb ⊢
          rcases hb.2 with ⟨x, ⟨_, hxB⟩, hDist⟩
          rw [if_neg haL, if_neg haR, if_pos haT] at hxB
          have hD1 : natDist b.1.val x.1.val ≤ t := le_trans (le_max_left _ _) hDist
          have hD2 : natDist b.2.val x.2.val ≤ t := le_trans (le_max_right _ _) hDist
          unfold natDist at hD1 hD2 ⊢
          exact ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
        have h1 := card_chebyshev_vert_seg m a.2.val a.1.val (yMid m - 1) t (by omega)
        have hlen : (yMid m - 1) - a.1.val + 1 + 2 * t ≤ m / 2 + 2 * t := by
          unfold yMid at *; omega
        exact le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.mul_le_mul_left _ hlen))
      · have haB : yMid m < a.1.val := by
          unfold T_core at haNotCore; omega
        have hsub :
            Finset.univ.filter (chebyshevBall (inwardChain m margin a) t) ⊆
            Finset.univ.filter (fun b : GridBlock m =>
              (yMid m + 1) ≤ b.1.val + t ∧ b.1.val ≤ a.1.val + t ∧
                natDist b.2.val a.2.val ≤ t) := by
          intro b hb; rw [Finset.mem_filter] at hb ⊢
          rcases hb.2 with ⟨x, ⟨_, hxB⟩, hDist⟩
          rw [if_neg haL, if_neg haR, if_neg haT] at hxB
          have hD1 : natDist b.1.val x.1.val ≤ t := le_trans (le_max_left _ _) hDist
          have hD2 : natDist b.2.val x.2.val ≤ t := le_trans (le_max_right _ _) hDist
          unfold natDist at hD1 hD2 ⊢
          exact ⟨Finset.mem_univ _, by omega, by omega, by omega⟩
        have h1 := card_chebyshev_vert_seg m a.2.val (yMid m + 1) a.1.val t (by omega)
        have hlen : a.1.val - (yMid m + 1) + 1 + 2 * t ≤ m / 2 + 2 * t := by
          unfold yMid at *; omega
        exact le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.mul_le_mul_left _ hlen))

/-- Exact closed-form sum: `3 * ∑_{t=0}^{k-1} (2t + 1) * (D + 2t) ≤ 3 * k² * D + 4 * k³`. -/
private lemma sum_dilation_cubic (k D : Nat) :
    3 * ∑ t ∈ Finset.range k, (2 * t + 1) * (D + 2 * t) ≤ 3 * (k ^ 2 * D) + 4 * k ^ 3 := by
  have hexact :
      ∀ n : Nat, 3 * ∑ t ∈ Finset.range n, (2 * t + 1) * (D + 2 * t) + 3 * n ^ 2 + n =
        3 * (n ^ 2 * D) + 4 * n ^ 3 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith
  have := hexact k
  omega

/--
**Lemma 3.1, Part 2 (`chebyshevEnvelope_card_bound`)**:
Exact natural-number cardinality bound on the Chebyshev-`k` envelope `Û_k`:
`3 * |Û_k| ≤ 3 * ((6k + 3)m + 4μ² + 12k² + 6k + k²·⌊m/2⌋) + 4k³`.
-/
theorem chebyshevEnvelope_card_bound {m margin k : Nat} (h : ValidMasterParams m margin)
    (targets : Fin k → GridBlock m)
    (hTargets : ∀ r : Fin k, CoreHittingTarget m margin (targets r)) :
    3 * (Finset.univ.filter (chebyshevEnvelope m margin k targets)).card ≤
      3 * ((6 * k + 3) * m + 4 * margin ^ 2 + 12 * k ^ 2 + 6 * k + k ^ 2 * (m / 2)) +
      4 * k ^ 3 := by
  let Acore := Finset.univ.filter (chebyshevBall (T_core m margin) k)
  let Acorn := Finset.univ.filter (C_corn m margin)
  let Achain (r : Fin k) :=
    Finset.univ.filter (chebyshevBall (inwardChain m margin (targets r)) (k - 1 - r.val))
  have hsub :
      Finset.univ.filter (chebyshevEnvelope m margin k targets) ⊆
        Acore ∪ (Acorn ∪ Finset.univ.biUnion Achain) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rcases hb.2 with h1 | h2 | ⟨r, hr⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hBiUnion :
      (Finset.univ.biUnion Achain).card ≤
        ∑ t ∈ Finset.range k, (2 * t + 1) * (m / 2 + 2 * t) := by
    calc
      (Finset.univ.biUnion Achain).card
        ≤ ∑ r : Fin k, (Achain r).card := Finset.card_biUnion_le
      _ ≤ ∑ r : Fin k, (2 * (k - 1 - r.val) + 1) * (m / 2 + 2 * (k - 1 - r.val)) := by
          apply Finset.sum_le_sum
          intro r _
          exact card_chebyshevBall_inwardChain_le h (hTargets r) (k - 1 - r.val)
      _ = ∑ t ∈ Finset.range k, (2 * t + 1) * (m / 2 + 2 * t) := by
          rw [← Fin.sum_univ_eq_sum_range (fun t => (2 * t + 1) * (m / 2 + 2 * t)) k]
          refine Finset.sum_bij (fun r _ => (⟨k - 1 - r.val, by omega⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro r₁ _ r₂ _ heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            exact Fin.ext (by omega)
          · intro t _
            refine ⟨⟨k - 1 - t.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hCard :
      (Finset.univ.filter (chebyshevEnvelope m margin k targets)).card ≤
        ((6 * k + 3) * m + 12 * k ^ 2 + 6 * k) + 4 * margin ^ 2 +
        ∑ t ∈ Finset.range k, (2 * t + 1) * (m / 2 + 2 * t) := by
    calc
      _ ≤ (Acore ∪ (Acorn ∪ Finset.univ.biUnion Achain)).card := Finset.card_le_card hsub
      _ ≤ Acore.card + (Acorn ∪ Finset.univ.biUnion Achain).card := Finset.card_union_le _ _
      _ ≤ Acore.card + (Acorn.card + (Finset.univ.biUnion Achain).card) :=
          Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ ((6 * k + 3) * m + 12 * k ^ 2 + 6 * k) + (4 * margin ^ 2 +
            ∑ t ∈ Finset.range k, (2 * t + 1) * (m / 2 + 2 * t)) :=
          Nat.add_le_add (card_chebyshevBall_core_le h k)
            (Nat.add_le_add (card_cCorn_le m margin) hBiUnion)
      _ = _ := by ring
  have hSum := sum_dilation_cubic k (m / 2)
  linarith

/-- Real-valued form of Lemma 3.1 matching the manuscript's `+(4/3)k³` term verbatim. -/
theorem chebyshevEnvelope_card_real {m margin k : Nat} (h : ValidMasterParams m margin)
    (targets : Fin k → GridBlock m)
    (hTargets : ∀ r : Fin k, CoreHittingTarget m margin (targets r)) :
    ((Finset.univ.filter (chebyshevEnvelope m margin k targets)).card : ℝ) ≤
      ((6 * k + 3) * m : ℝ) + 4 * (margin : ℝ) ^ 2 + 12 * (k : ℝ) ^ 2 + 6 * (k : ℝ) +
      (k : ℝ) ^ 2 * ((m / 2 : Nat) : ℝ) + (4 / 3 : ℝ) * (k : ℝ) ^ 3 := by
  have hNat := chebyshevEnvelope_card_bound h targets hTargets
  have hReal : (3 * ((Finset.univ.filter (chebyshevEnvelope m margin k targets)).card : ℝ)) ≤
      3 * (((6 * k + 3) * m : ℝ) + 4 * (margin : ℝ) ^ 2 + 12 * (k : ℝ) ^ 2 + 6 * (k : ℝ) +
      (k : ℝ) ^ 2 * ((m / 2 : Nat) : ℝ)) + 4 * (k : ℝ) ^ 3 := by
    exact_mod_cast hNat
  linarith

/-! ## Section 2: Upward-Step Dilation Injection (Lemma 3.3(b)) -/

/-- Radius-1 max dilation `g(i) := max(h(i - 1), h(i), h(i + 1))`. -/
def ribDilation (h : Nat → Nat) (i : Nat) : Nat :=
  max (h (i - 1)) (max (h i) (h (i + 1)))

/--
**Core Dilation-Injection Step**:
Whenever `ribDilation h (i + 1) > ribDilation h i`, the maximum at `i + 1` must be
attained strictly by `h (i + 2)`, forcing `h (i + 2) > h (i + 1)`.
-/
theorem upward_steps_dilation_step (h : Nat → Nat) (i : Nat)
    (hgt : ribDilation h (i + 1) > ribDilation h i) :
    h (i + 2) > h (i + 1) := by
  unfold ribDilation at hgt
  simp only [Nat.add_sub_cancel] at hgt
  change h (i + 1 + 1) > h (i + 1)
  omega

/-- Set of upward-step indices `i < M` where `h (i + 1) > h i`. -/
def upwardSteps (h : Nat → Nat) (M : Nat) : Finset Nat :=
  (Finset.range M).filter (fun i => h (i + 1) > h i)

/--
One raid update along a straight rib bank:
- On the walked wall-follow arc `[a, b]` (`1 ≤ a ≤ b`), `h' i = 1 + ribDilation h i`.
- On the optional target-rib spur `b + 1`, `h' (b + 1) ≥ h (b + 1)` (monotonic raise).
- Everywhere else (`i < a` or `i > b + 1`), `h' i = h i`.
-/
def IsRaidHeightUpdate (h h' : Nat → Nat) (a b : Nat) : Prop :=
  1 ≤ a ∧ a ≤ b ∧
  (∀ i, a ≤ i → i ≤ b → h' i = 1 + ribDilation h i) ∧
  h (b + 1) ≤ h' (b + 1) ∧
  (∀ i, i < a ∨ b + 1 < i → h' i = h i)

/--
**Lemma 3.3(b), Single-Raid Bound (`upward_steps_raid_bound`)**:
Every raid along an arc `[a, b]` inside the `M`-rib bank (`b < M`) adds at most `2`
upward steps globally (`i = a - 1` and `i = b`); all other upward steps of `h'`
inject disjointly into upward steps of `h`.
-/
theorem upward_steps_raid_bound {h h' : Nat → Nat} {a b M : Nat}
    (hUpd : IsRaidHeightUpdate h h' a b) (hbM : b < M) :
    (upwardSteps h' M).card ≤ (upwardSteps h M).card + 2 := by
  rcases hUpd with ⟨ha1, hab, hArc, hSpur, hOut⟩
  let endpoints : Finset Nat := {a - 1, b}
  let R : Finset Nat := (upwardSteps h' M) \ endpoints
  let φ : Nat → Nat := fun i => if a ≤ i ∧ i < b then i + 1 else i
  have hMap : ∀ i ∈ R, φ i ∈ upwardSteps h M := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    rcases hi with ⟨hiUp, hiNotEnd⟩
    rw [upwardSteps, Finset.mem_filter, Finset.mem_range] at hiUp ⊢
    rcases hiUp with ⟨hiM, hgt'⟩
    have hne1 : i ≠ a - 1 := fun heq => hiNotEnd (by simp [endpoints, heq])
    have hne2 : i ≠ b := fun heq => hiNotEnd (by simp [endpoints, heq])
    by_cases hMid : a ≤ i ∧ i < b
    · have hφ : φ i = i + 1 := if_pos hMid
      rw [hφ]
      have hi1 : h' i = 1 + ribDilation h i := hArc i hMid.1 (by omega)
      have hi2 : h' (i + 1) = 1 + ribDilation h (i + 1) := hArc (i + 1) (by omega) (by omega)
      rw [hi1, hi2] at hgt'
      have hdil : ribDilation h (i + 1) > ribDilation h i := by omega
      exact ⟨by omega, upward_steps_dilation_step h i hdil⟩
    · have hφ : φ i = i := if_neg hMid
      rw [hφ]
      refine ⟨hiM, ?_⟩
      by_cases hLeft : i + 1 < a
      · rw [hOut i (Or.inl (by omega)), hOut (i + 1) (Or.inl hLeft)] at hgt'
        exact hgt'
      · by_cases hSpurIdx : i = b + 1
        · subst hSpurIdx
          have heq : h' (b + 1 + 1) = h (b + 1 + 1) := hOut (b + 1 + 1) (Or.inr (by omega))
          rw [heq] at hgt'
          omega
        · have hRight : b + 1 < i := by omega
          rw [hOut i (Or.inr hRight), hOut (i + 1) (Or.inr (by omega))] at hgt'
          exact hgt'
  have hInj : Set.InjOn φ (R : Set Nat) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hi hj
    have hi1 : i ≠ a - 1 := fun h => hi.2 (by simp [endpoints, h])
    have hi2 : i ≠ b := fun h => hi.2 (by simp [endpoints, h])
    have hj1 : j ≠ a - 1 := fun h => hj.2 (by simp [endpoints, h])
    have hj2 : j ≠ b := fun h => hj.2 (by simp [endpoints, h])
    dsimp only [φ] at heq
    split_ifs at heq with h1 h2 h2 <;> omega
  have hRle : R.card ≤ (upwardSteps h M).card :=
    Finset.card_le_card_of_injOn φ hMap hInj
  have hEndLe : endpoints.card ≤ 2 := Finset.card_le_two
  have hSub : upwardSteps h' M ⊆ R ∪ endpoints := by
    intro i hi
    by_cases he : i ∈ endpoints
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, he⟩)
  calc
    (upwardSteps h' M).card
      ≤ (R ∪ endpoints).card := Finset.card_le_card hSub
    _ ≤ R.card + endpoints.card := Finset.card_union_le _ _
    _ ≤ (upwardSteps h M).card + 2 := Nat.add_le_add hRle hEndLe

/--
**Lemma 3.3(b), `k`-Raid Induction (`upward_steps_after_k_raids`)**:
Starting from an initial height profile `h 0` with `≤ 4` upward steps (the 4 end-cap
walls), after `k` raids inside the bank `[0, M)` at most `2 * k + 4` ribs satisfy
`h k (i + 1) > h k i`.
-/
theorem upward_steps_after_k_raids (M : Nat) (hseq : Nat → Nat → Nat)
    (h0 : (upwardSteps (hseq 0) M).card ≤ 4)
    (hStep : ∀ j, ∃ a b, b < M ∧ IsRaidHeightUpdate (hseq j) (hseq (j + 1)) a b) :
    ∀ k, (upwardSteps (hseq k) M).card ≤ 2 * k + 4 := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rcases hStep k with ⟨a, b, hbM, hUpd⟩
    have h1 := upward_steps_raid_bound hUpd hbM
    omega

/-! ## Section 3: `T_rescue` Exponential Tail Bound (Theorem 3.4, Part 3) -/

/--
**Theorem 3.4, Part 3 — Log Comparison (`rescue_tail_log_bound`)**:
For any `q ≤ f₀` and `0 ≤ c₀ ≤ f₀ - q + 1`,
`∏_{r=0}^{q-1} (1 - c₀ / (f₀ - r)) ≤ exp(-c₀ · log((f₀ + 1) / (f₀ - q + 1)))`.
-/
theorem rescue_tail_log_bound (f₀ q : Nat) (c₀ : ℝ)
    (hqf : q ≤ f₀)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_le : c₀ ≤ ((f₀ - q + 1 : Nat) : ℝ)) :
    ∏ r ∈ Finset.range q, (1 - c₀ / ((f₀ - r : Nat) : ℝ)) ≤
      Real.exp (-c₀ * Real.log (((f₀ + 1 : Nat) : ℝ) / ((f₀ - q + 1 : Nat) : ℝ))) := by
  -- Step 1: Bound each factor `1 - x ≤ exp(-x)` since every factor is nonnegative.
  have hProdExp :
      ∏ r ∈ Finset.range q, (1 - c₀ / ((f₀ - r : Nat) : ℝ)) ≤
      ∏ r ∈ Finset.range q, Real.exp (-(c₀ / ((f₀ - r : Nat) : ℝ))) := by
    apply Finset.prod_le_prod
    · intro r hr
      rw [Finset.mem_range] at hr
      have hden_pos : (0 : ℝ) < ((f₀ - r : Nat) : ℝ) := by exact_mod_cast (show 0 < f₀ - r by omega)
      have hle_den : ((f₀ - q + 1 : Nat) : ℝ) ≤ ((f₀ - r : Nat) : ℝ) := by
        exact_mod_cast (show f₀ - q + 1 ≤ f₀ - r by omega)
      have hdiv_le : c₀ / ((f₀ - r : Nat) : ℝ) ≤ 1 := by
        rw [div_le_one hden_pos]
        linarith
      linarith
    · intro r _
      have h := Real.add_one_le_exp (-(c₀ / ((f₀ - r : Nat) : ℝ)))
      linarith
  -- Step 2: Collapse product of exponentials to exponential of sum.
  rw [← Real.exp_sum] at hProdExp
  -- Step 3: Compare each `1 / (f₀ - r)` against `log(f₀ - r + 1) - log(f₀ - r)` and telescope.
  have hTermLog : ∀ r ∈ Finset.range q,
      Real.log (((f₀ - r + 1 : Nat) : ℝ)) - Real.log (((f₀ - r : Nat) : ℝ)) ≤
        1 / ((f₀ - r : Nat) : ℝ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hden_pos : (0 : ℝ) < ((f₀ - r : Nat) : ℝ) := by exact_mod_cast (show 0 < f₀ - r by omega)
    have hnum_pos : (0 : ℝ) < ((f₀ - r + 1 : Nat) : ℝ) := by
      exact_mod_cast (show 0 < f₀ - r + 1 by omega)
    have hdiv_pos : (0 : ℝ) < ((f₀ - r + 1 : Nat) : ℝ) / ((f₀ - r : Nat) : ℝ) :=
      div_pos hnum_pos hden_pos
    rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    have hsub : ((f₀ - r + 1 : Nat) : ℝ) / ((f₀ - r : Nat) : ℝ) - 1 =
        1 / ((f₀ - r : Nat) : ℝ) := by
      push_cast
      field_simp [hden_pos.ne']
    linarith
  have hTelescope :
      ∀ n : Nat, n ≤ f₀ →
        ∑ r ∈ Finset.range n,
          (Real.log (((f₀ - r + 1 : Nat) : ℝ)) - Real.log (((f₀ - r : Nat) : ℝ))) =
        Real.log (((f₀ + 1 : Nat) : ℝ)) - Real.log (((f₀ - n + 1 : Nat) : ℝ)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have heq : f₀ - n = f₀ - (n + 1) + 1 := by omega
      rw [heq]
      ring
  have hSumLog :
      Real.log (((f₀ + 1 : Nat) : ℝ) / ((f₀ - q + 1 : Nat) : ℝ)) ≤
        ∑ r ∈ Finset.range q, 1 / ((f₀ - r : Nat) : ℝ) := by
    have hnum_pos : (0 : ℝ) < ((f₀ + 1 : Nat) : ℝ) := by exact_mod_cast (show 0 < f₀ + 1 by omega)
    have hden_pos : (0 : ℝ) < ((f₀ - q + 1 : Nat) : ℝ) := by
      exact_mod_cast (show 0 < f₀ - q + 1 by omega)
    rw [Real.log_div hnum_pos.ne' hden_pos.ne', ← hTelescope q hqf]
    exact Finset.sum_le_sum hTermLog
  have hSumEq :
      ∑ r ∈ Finset.range q, -(c₀ / ((f₀ - r : Nat) : ℝ)) =
        -c₀ * ∑ r ∈ Finset.range q, 1 / ((f₀ - r : Nat) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [hSumEq] at hProdExp
  refine le_trans hProdExp (Real.exp_le_exp.mpr ?_)
  nlinarith

/--
**Theorem 3.4, Part 3 — Exponential `e^{-2 c₀}` Tail Bound (`rescue_tail_exp_bound`)**:
For `f₀ ≥ 25` (automatic in Theorem 3.4 since `f₀ > F_switch ≥ 24 |V(T_core)|`),
`1 ≤ q ≤ f₀` with `10 * (f₀ - q) ≤ f₀` (i.e., `q ≥ 0.90 f₀`), and `0 ≤ c₀ ≤ f₀ - q + 1`,
`∏_{r=0}^{q-1} (1 - c₀ / (f₀ - r)) ≤ exp(-2 c₀)`.
-/
theorem rescue_tail_exp_bound (f₀ q : Nat) (c₀ : ℝ)
    (hf₀ : 25 ≤ f₀) (hqf : q ≤ f₀)
    (hfrac : 10 * (f₀ - q) ≤ f₀)
    (hc₀_nonneg : 0 ≤ c₀) (hc₀_le : c₀ ≤ ((f₀ - q + 1 : Nat) : ℝ)) :
    ∏ r ∈ Finset.range q, (1 - c₀ / ((f₀ - r : Nat) : ℝ)) ≤ Real.exp (-2 * c₀) := by
  have h1 := rescue_tail_log_bound f₀ q c₀ hqf hc₀_nonneg hc₀_le
  -- Show `(f₀ + 1) / (f₀ - q + 1) ≥ 52 / 7 > exp 2`, hence `log(...) ≥ 2`.
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he2_lt : Real.exp 2 < (52 / 7 : ℝ) := by
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    have he1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hden_pos : (0 : ℝ) < ((f₀ - q + 1 : Nat) : ℝ) := by
    exact_mod_cast (show 0 < f₀ - q + 1 by omega)
  have hf₀_real : (25 : ℝ) ≤ (f₀ : ℝ) := by exact_mod_cast hf₀
  have hfrac_real : (10 : ℝ) * ((f₀ - q : Nat) : ℝ) ≤ (f₀ : ℝ) := by exact_mod_cast hfrac
  have hratio_ge : (52 / 7 : ℝ) ≤ ((f₀ + 1 : Nat) : ℝ) / ((f₀ - q + 1 : Nat) : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    push_cast
    linarith
  have hlog_ge_two : (2 : ℝ) ≤ Real.log (((f₀ + 1 : Nat) : ℝ) / ((f₀ - q + 1 : Nat) : ℝ)) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) (le_trans he2_lt.le hratio_ge)
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  nlinarith

/-! ## Section 4: Unconditional `Ω(N^{3/2})` `L₁`-Ball Cardinality (Theorem 5.1) -/

/-- Exact `Finset` of integer lattice points within `L₁` distance `r` of `(x₀, y₀)`. -/
def l1Ball (x₀ y₀ : ℤ) (r : Nat) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (x₀ - r) (x₀ + r)) ×ˢ (Finset.Icc (y₀ - r) (y₀ + r))).filter
    (fun p => (p.1 - x₀).natAbs + (p.2 - y₀).natAbs ≤ r)

lemma mem_l1Ball_iff (x₀ y₀ : ℤ) (r : Nat) (p : ℤ × ℤ) :
    p ∈ l1Ball x₀ y₀ r ↔ (p.1 - x₀).natAbs + (p.2 - y₀).natAbs ≤ r := by
  unfold l1Ball
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> omega

/--
**Theorem 5.1, Exact `L₁`-Ball Cardinality (`l1Ball_card`)**:
For every center `(x₀, y₀) ∈ ℤ²` and radius `r : Nat`,
`|(l1Ball x₀ y₀ r)| = 2r² + 2r + 1`.
-/
theorem l1Ball_card (x₀ y₀ : ℤ) (r : Nat) :
    (l1Ball x₀ y₀ r).card = 2 * r ^ 2 + 2 * r + 1 := by
  induction r with
  | zero =>
    have heq : l1Ball x₀ y₀ 0 = {(x₀, y₀)} := by
      ext p
      rw [mem_l1Ball_iff, Finset.mem_singleton]
      constructor
      · intro h
        apply Prod.ext <;> omega
      · rintro rfl; simp
    rw [heq]; simp
  | succ r ih =>
    -- Partition `l1Ball x₀ y₀ (r + 1)` into `l1Ball x₀ y₀ r` plus the 4 disjoint diamond sides.
    let eNE : Finset (ℤ × ℤ) :=
      (Finset.range (r + 1)).image (fun k : Nat => (x₀ + (k : ℤ), y₀ + ((r + 1 - k : Nat) : ℤ)))
    let eSE : Finset (ℤ × ℤ) :=
      (Finset.range (r + 1)).image (fun k : Nat => (x₀ + ((r + 1 - k : Nat) : ℤ), y₀ - (k : ℤ)))
    let eSW : Finset (ℤ × ℤ) :=
      (Finset.range (r + 1)).image (fun k : Nat => (x₀ - (k : ℤ), y₀ - ((r + 1 - k : Nat) : ℤ)))
    let eNW : Finset (ℤ × ℤ) :=
      (Finset.range (r + 1)).image (fun k : Nat => (x₀ - ((r + 1 - k : Nat) : ℤ), y₀ + (k : ℤ)))
    have hcNE : eNE.card = r + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range (r + 1)
      · intro a ha b hb heq
        have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
    have hcSE : eSE.card = r + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range (r + 1)
      · intro a ha b hb heq
        have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
    have hcSW : eSW.card = r + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range (r + 1)
      · intro a ha b hb heq
        have h1 := congrArg Prod.fst heq; dsimp only at h1; omega
    have hcNW : eNW.card = r + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range (r + 1)
      · intro a ha b hb heq
        have h2 := congrArg Prod.snd heq; dsimp only at h2; omega
    -- Exact membership characterizations for the 4 edges (quadrant signs make disjointness trivial).
    have hmemNE : ∀ p, p ∈ eNE ↔
        (p.1 - x₀).natAbs + (p.2 - y₀).natAbs = r + 1 ∧ x₀ ≤ p.1 ∧ y₀ < p.2 := by
      intro ⟨px, py⟩; simp only [eNE, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨?_, by omega, by omega⟩; omega
      · rintro ⟨hd, hx, hy⟩
        refine ⟨(px - x₀).toNat, by omega, ?_⟩
        apply Prod.ext <;> omega
    have hmemSE : ∀ p, p ∈ eSE ↔
        (p.1 - x₀).natAbs + (p.2 - y₀).natAbs = r + 1 ∧ x₀ < p.1 ∧ p.2 ≤ y₀ := by
      intro ⟨px, py⟩; simp only [eSE, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨?_, by omega, by omega⟩; omega
      · rintro ⟨hd, hx, hy⟩
        refine ⟨(y₀ - py).toNat, by omega, ?_⟩
        apply Prod.ext <;> omega
    have hmemSW : ∀ p, p ∈ eSW ↔
        (p.1 - x₀).natAbs + (p.2 - y₀).natAbs = r + 1 ∧ p.1 ≤ x₀ ∧ p.2 < y₀ := by
      intro ⟨px, py⟩; simp only [eSW, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨?_, by omega, by omega⟩; omega
      · rintro ⟨hd, hx, hy⟩
        refine ⟨(x₀ - px).toNat, by omega, ?_⟩
        apply Prod.ext <;> omega
    have hmemNW : ∀ p, p ∈ eNW ↔
        (p.1 - x₀).natAbs + (p.2 - y₀).natAbs = r + 1 ∧ p.1 < x₀ ∧ y₀ ≤ p.2 := by
      intro ⟨px, py⟩; simp only [eNW, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨k, hk, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        refine ⟨?_, by omega, by omega⟩; omega
      · rintro ⟨hd, hx, hy⟩
        refine ⟨(py - y₀).toNat, by omega, ?_⟩
        apply Prod.ext <;> omega
    have hunion :
        l1Ball x₀ y₀ (r + 1) = l1Ball x₀ y₀ r ∪ (eNE ∪ (eSE ∪ (eSW ∪ eNW))) := by
      ext p
      simp only [Finset.mem_union, mem_l1Ball_iff, hmemNE, hmemSE, hmemSW, hmemNW]
      constructor
      · intro h
        by_cases hle : (p.1 - x₀).natAbs + (p.2 - y₀).natAbs ≤ r
        · exact Or.inl hle
        · have heq : (p.1 - x₀).natAbs + (p.2 - y₀).natAbs = r + 1 := by omega
          right
          by_cases hx1 : x₀ ≤ p.1
          · by_cases hy1 : y₀ < p.2
            · exact Or.inl ⟨heq, hx1, hy1⟩
            · by_cases hx2 : x₀ < p.1
              · exact Or.inr (Or.inl ⟨heq, hx2, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨heq, by omega, by omega⟩))
          · by_cases hy2 : y₀ ≤ p.2
            · exact Or.inr (Or.inr (Or.inr ⟨heq, by omega, hy2⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨heq, by omega, by omega⟩))
      · rintro (h | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩) <;> omega
    have hd1 : _root_.Disjoint (l1Ball x₀ y₀ r) (eNE ∪ (eSE ∪ (eSW ∪ eNW))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [mem_l1Ball_iff] at hp1
      simp only [Finset.mem_union, hmemNE, hmemSE, hmemSW, hmemNW] at hp2
      rcases hp2 with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have hd2 : _root_.Disjoint eNE (eSE ∪ (eSW ∪ eNW)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [hmemNE] at hp1
      simp only [Finset.mem_union, hmemSE, hmemSW, hmemNW] at hp2
      rcases hp2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    have hd3 : _root_.Disjoint eSE (eSW ∪ eNW) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [hmemSE] at hp1
      simp only [Finset.mem_union, hmemSW, hmemNW] at hp2
      rcases hp2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    have hd4 : _root_.Disjoint eSW eNW := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [hmemSW] at hp1; rw [hmemNW] at hp2; omega
    rw [hunion,
      Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd3,
      Finset.card_union_of_disjoint hd4,
      ih, hcNE, hcSE, hcSW, hcNW]
    ring

/--
**Theorem 5.1, Eighth-Board Density Bound (`l1Ball_le_eighth`)**:
For every `N ≥ 104` (in particular every even `n ≥ 12`, where `N = n² ≥ 144`) and
`r = ⌊√N / 5⌋`, `8 * |l1Ball x₀ y₀ r| ≤ N`.
-/
theorem l1Ball_le_eighth (x₀ y₀ : ℤ) (N : Nat) (hN : 104 ≤ N) :
    8 * (l1Ball x₀ y₀ (Nat.sqrt N / 5)).card ≤ N := by
  rw [l1Ball_card]
  set s := Nat.sqrt N
  set r := s / 5
  have hsq : s * s ≤ N := Nat.sqrt_le N
  have h5r : 5 * r ≤ s := Nat.mul_div_le s 5
  have h25r2 : 25 * r ^ 2 ≤ N := by
    have : (5 * r) * (5 * r) ≤ s * s := Nat.mul_le_mul h5r h5r
    linarith
  by_cases hr2 : r ≤ 2
  · have hpoly : 8 * (2 * r ^ 2 + 2 * r + 1) ≤ 104 := by
      interval_cases r <;> omega
    omega
  · have hr3 : 3 ≤ r := by omega
    nlinarith

/-! ## Section 5: Concentric-Shell Mixed-Square Double Counting (Lemma 5.3) -/

/-- The `s × s` grid square `Q_{a,b} = [a·s, (a+1)·s) × [b·s, (b+1)·s)`. -/
def squareQ (s : Nat) (q : ℤ × ℤ) (p : ℤ × ℤ) : Prop :=
  q.1 * s ≤ p.1 ∧ p.1 < (q.1 + 1) * s ∧ q.2 * s ≤ p.2 ∧ p.2 < (q.2 + 1) * s

/-- The concentric `3s × 3s` dilation `3Q_{a,b} = [(a-1)·s, (a+2)·s) × [(b-1)·s, (b+2)·s)`. -/
def dilated3Q (s : Nat) (q : ℤ × ℤ) (p : ℤ × ℤ) : Prop :=
  (q.1 - 1) * s ≤ p.1 ∧ p.1 < (q.1 + 2) * s ∧
  (q.2 - 1) * s ≤ p.2 ∧ p.2 < (q.2 + 2) * s

instance instDecidableDilated3Q (s : Nat) (q p : ℤ × ℤ) : Decidable (dilated3Q s q p) := by
  unfold dilated3Q; infer_instance

/-- Distance from integer `x` to the closed interval `[lo, hi]`. -/
def intDistIcc (lo hi x : ℤ) : ℤ :=
  max (lo - x) (max 0 (x - hi))

/--
The `t`-th concentric perimeter ring `S_t ⊂ 3Q_{a,b}` (`0 ≤ t < s`) surrounding `Q_{a,b}`
at `L_∞` distance `t + 1` from `Q_{a,b}`.
-/
def ring3Q (s : Nat) (q : ℤ × ℤ) (t : Nat) (p : ℤ × ℤ) : Prop :=
  max (intDistIcc (q.1 * s) ((q.1 + 1) * s - 1) p.1)
      (intDistIcc (q.2 * s) ((q.2 + 1) * s - 1) p.2) = (t + 1 : ℤ)

/-- Every concentric ring `S_t` (`t < s`) lies strictly inside `3Q_{a,b}`. -/
theorem ring3Q_subset_dilated3Q {s t : Nat} (ht : t < s) {q p : ℤ × ℤ}
    (hr : ring3Q s q t p) : dilated3Q s q p := by
  unfold ring3Q intDistIcc at hr
  unfold dilated3Q
  have ht1 : (t + 1 : ℤ) ≤ (s : ℤ) := by omega
  have h1 : max (q.1 * s - p.1) (max 0 (p.1 - ((q.1 + 1) * s - 1))) ≤ (s : ℤ) := by
    have := le_max_left
      (max (q.1 * s - p.1) (max 0 (p.1 - ((q.1 + 1) * s - 1))))
      (max (q.2 * s - p.2) (max 0 (p.2 - ((q.2 + 1) * s - 1))))
    linarith
  have h2 : max (q.2 * s - p.2) (max 0 (p.2 - ((q.2 + 1) * s - 1))) ≤ (s : ℤ) := by
    have := le_max_right
      (max (q.1 * s - p.1) (max 0 (p.1 - ((q.1 + 1) * s - 1))))
      (max (q.2 * s - p.2) (max 0 (p.2 - ((q.2 + 1) * s - 1))))
    linarith
  have h1a : q.1 * s - p.1 ≤ s := le_trans (le_max_left _ _) h1
  have h1b : p.1 - ((q.1 + 1) * s - 1) ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h1)
  have h2a : q.2 * s - p.2 ≤ s := le_trans (le_max_left _ _) h2
  have h2b : p.2 - ((q.2 + 1) * s - 1) ≤ s :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) h2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Distinct concentric rings `S_{t₁}, S_{t₂}` are pairwise disjoint. -/
theorem ring3Q_disjoint {s t₁ t₂ : Nat} {q p : ℤ × ℤ}
    (h1 : ring3Q s q t₁ p) (h2 : ring3Q s q t₂ p) : t₁ = t₂ := by
  unfold ring3Q at h1 h2
  omega

/--
If a finite boundary set `B` intersects all `s` concentric rings `S_0, ..., S_{s-1}`
around `Q_q`, then `|B ∩ 3Q_q| ≥ s`.
-/
theorem boundary_hits_rings_card_ge {s : Nat} {q : ℤ × ℤ} {B : Finset (ℤ × ℤ)}
    (hRings : ∀ t : Fin s, ∃ p ∈ B, ring3Q s q t.val p) :
    s ≤ (B.filter (dilated3Q s q)).card := by
  classical
  choose f hfB hfRing using hRings
  have hMap : ∀ t ∈ (Finset.univ : Finset (Fin s)), f t ∈ B.filter (dilated3Q s q) := by
    intro t _
    exact Finset.mem_filter.mpr ⟨hfB t, ring3Q_subset_dilated3Q t.isLt (hfRing t)⟩
  have hInj : Set.InjOn f ((Finset.univ : Finset (Fin s)) : Set (Fin s)) := by
    intro t₁ _ t₂ _ heq
    apply Fin.ext
    exact ring3Q_disjoint (hfRing t₁) (heq ▸ hfRing t₂)
  have hle := Finset.card_le_card_of_injOn f hMap hInj
  simpa using hle

/--
Every cell `p ∈ ℤ²` belongs to at most `9` concentric `3s × 3s` dilations `3Q_{a,b}`
(specifically the `3 × 3` neighborhood `{a₀-1, a₀, a₀+1} × {b₀-1, b₀, b₀+1}` of its
containing square `(a₀, b₀) = (⌊p.1/s⌋, ⌊p.2/s⌋)`).
-/
theorem dilated3Q_cover_card_le {s : Nat} (hs : 0 < s) (M : Finset (ℤ × ℤ)) (p : ℤ × ℤ) :
    (M.filter (fun q => dilated3Q s q p)).card ≤ 9 := by
  have hsZ : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  let a₀ : ℤ := p.1 / (s : ℤ)
  let b₀ : ℤ := p.2 / (s : ℤ)
  have haLo : a₀ * s ≤ p.1 := by
    have := Int.ediv_mul_le p.1 hsZ.ne'
    simpa [a₀] using this
  have haHi : p.1 < (a₀ + 1) * s := by
    have hmod := Int.emod_lt_of_pos p.1 hsZ
    have hdiv := Int.ediv_add_emod p.1 (s : ℤ)
    have : a₀ * s + p.1 % (s : ℤ) = p.1 := by simpa [a₀, mul_comm] using hdiv
    linarith
  have hbLo : b₀ * s ≤ p.2 := by
    have := Int.ediv_mul_le p.2 hsZ.ne'
    simpa [b₀] using this
  have hbHi : p.2 < (b₀ + 1) * s := by
    have hmod := Int.emod_lt_of_pos p.2 hsZ
    have hdiv := Int.ediv_add_emod p.2 (s : ℤ)
    have : b₀ * s + p.2 % (s : ℤ) = p.2 := by simpa [b₀, mul_comm] using hdiv
    linarith
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (a₀ - 1) (a₀ + 1)) ×ˢ (Finset.Icc (b₀ - 1) (b₀ + 1))
  have hsub : M.filter (fun q => dilated3Q s q p) ⊆ box := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq.2 with ⟨hx1, hx2, hy1, hy2⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hqa1 : a₀ - 1 ≤ q.1 := by
      by_contra hlt; push_neg at hlt
      have : q.1 + 2 ≤ a₀ := by omega
      have : (q.1 + 2) * s ≤ a₀ * s := mul_le_mul_of_nonneg_right this hsZ.le
      linarith
    have hqa2 : q.1 ≤ a₀ + 1 := by
      by_contra hlt; push_neg at hlt
      have : a₀ + 1 ≤ q.1 - 1 := by omega
      have : (a₀ + 1) * s ≤ (q.1 - 1) * s := mul_le_mul_of_nonneg_right this hsZ.le
      linarith
    have hqb1 : b₀ - 1 ≤ q.2 := by
      by_contra hlt; push_neg at hlt
      have : q.2 + 2 ≤ b₀ := by omega
      have : (q.2 + 2) * s ≤ b₀ * s := mul_le_mul_of_nonneg_right this hsZ.le
      linarith
    have hqb2 : q.2 ≤ b₀ + 1 := by
      by_contra hlt; push_neg at hlt
      have : b₀ + 1 ≤ q.2 - 1 := by omega
      have : (b₀ + 1) * s ≤ (q.2 - 1) * s := mul_le_mul_of_nonneg_right this hsZ.le
      linarith
    exact ⟨⟨hqa1, hqa2⟩, ⟨hqb1, hqb2⟩⟩
  have hBoxCard : box.card = 9 := by
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
    have h1 : a₀ + 1 + 1 - (a₀ - 1) = 3 := by ring
    have h2 : b₀ + 1 + 1 - (b₀ - 1) = 3 := by ring
    rw [h1, h2]
    decide
  calc
    (M.filter (fun q => dilated3Q s q p)).card ≤ box.card := Finset.card_le_card hsub
    _ = 9 := hBoxCard

/--
**Lemma 5.3, Concentric-Shell Double Counting (`concentric_shell_mixed_bound`)**:
If `M` is any finite set of `s × s` squares (`s > 0`) such that the boundary `B` meets
all `s` concentric rings `S_0, ..., S_{s-1} ⊂ 3Q_q` of every `q ∈ M`, then
`s * |M| ≤ 9 * |B|`.
-/
theorem concentric_shell_mixed_bound {s : Nat} (hs : 0 < s)
    (M B : Finset (ℤ × ℤ))
    (hMixed : ∀ q ∈ M, ∀ t : Fin s, ∃ p ∈ B, ring3Q s q t.val p) :
    s * M.card ≤ 9 * B.card := by
  have hLHS : s * M.card ≤ ∑ q ∈ M, (B.filter (dilated3Q s q)).card := by
    calc
      s * M.card = ∑ _q ∈ M, s := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ M, (B.filter (dilated3Q s q)).card :=
          Finset.sum_le_sum (fun q hq => boundary_hits_rings_card_ge (hMixed q hq))
  have hSwap :
      ∑ q ∈ M, (B.filter (dilated3Q s q)).card =
      ∑ p ∈ B, (M.filter (fun q => dilated3Q s q p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hRHS : ∑ p ∈ B, (M.filter (fun q => dilated3Q s q p)).card ≤ 9 * B.card := by
    calc
      ∑ p ∈ B, (M.filter (fun q => dilated3Q s q p)).card
        ≤ ∑ _p ∈ B, 9 := Finset.sum_le_sum (fun p _ => dilated3Q_cover_card_le hs M p)
      _ = 9 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  linarith

end SnakeProof
