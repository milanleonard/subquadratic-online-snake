import SnakeProof.Basic
import SnakeProof.TreeCycle

/-!
# SnakeProof.GridMaster

Concrete instantiation of `RibTree` and `ParentTreeSpec` on the `m × m` 2×2-block grid
`GridBlock m := Fin m × Fin m` (subdividing the `2m × 2m` cell grid) for the `R = 1`
T-capped Fixed-Master tree `T_master`:

1. **Grid Geometry & 4-Neighbor Manhattan-1 Legality (`IsGridStep`, `nextCell_manhattan_one`)**:
   - Connects the 4 block quadrants `Quad = Fin 4` (`0=NW, 1=NE, 2=SE, 3=SW`) to exact
     pixel coordinates `(row, col)` in `{0, ..., 2m - 1}²` and proves every `nextCell G`
     step on a grid-legal `BlockGraph` moves by Manhattan ($L_1$) distance `1`.

2. **Concrete `R = 1` Master `RibTree` (`masterRibTree`)**:
   - `Gamma_outer m`: the `4(m - 1)` border blocks of `Fin m × Fin m`.
   - `T_core m margin`: horizontal spine-to-tip bar at `y₀ = m / 2` plus vertical T-caps
     at `c_spine = margin` and `c_tip = m - 1 - margin`.
   - Straight inward perpendicular ribs from all 4 sides partitioning `(Fin m × Fin m) \ (Gamma_outer ∪ T_core)`.
   - Unique bridge edge `e_bridge = {(y₀, c_spine - 1), (y₀, c_spine)}` attaching `T_core`.
   - Proves all `RibTree` axioms (`outer_root`, `non_outer_has_parent`, `parent_depth_lt`,
     `core_downward`), `master_rib_depth_le_half` (`depth ≤ m / 2` outside `T_core`), and
     `master_unique_bridge_edge` for every valid `m` and `margin` (`1 ≤ margin`, `2 * margin + 1 < m`).

3. **Concrete Spanning Cycles of `T_master` and `T_master \ U` (`master_spanning_cycle`, `master_complement_cycle`)**:
   - Proves Lemma 2.1: for every `RibConvex`, `CoreConsistent`
     set `U` disjoint from `Gamma_outer`, `T_master \ U` is a single rooted spanning tree on
     `V \ U` inducing a Hamiltonian `SimpleCycle` of exact length `4 * |V \ U| = 4 * m² - 4 * |U|`.
-/

namespace SnakeProof

/-! ## Section 1: `m × m` Block Grid & `2m × 2m` Cell Grid Adjacency -/

/-- A 2×2 block at `(row, col)` on the `m × m` block grid. -/
abbrev GridBlock (m : Nat) := Fin m × Fin m

/-- Absolute difference between two natural numbers (`if`-free form `(a - b) + (b - a)`). -/
def natDist (a b : Nat) : Nat :=
  (a - b) + (b - a)

/-- $L_1$ Manhattan distance between two coordinates `(r₁, c₁)` and `(r₂, c₂)`. -/
def manhattan2D (p₁ p₂ : Nat × Nat) : Nat :=
  natDist p₁.1 p₂.1 + natDist p₁.2 p₂.2

/--
`IsGridStep u q v` states that `v` is the 4-neighbor block of `u` across wall `q`
under the clockwise quadrant convention (`0=NW, 1=NE, 2=SE, 3=SW`):
- `q = 1`: North (`u.row = v.row + 1`, `u.col = v.col`)
- `q = 2`: East  (`v.row = u.row`, `v.col = u.col + 1`)
- `q = 3`: South (`v.row = u.row + 1`, `v.col = u.col`)
- `q = 0`: West  (`u.row = v.row`, `u.col = v.col + 1`)
-/
def IsGridStep {m : Nat} (u : GridBlock m) (q : Quad) (v : GridBlock m) : Prop :=
  match q.val with
  | 0 => u.1.val = v.1.val ∧ u.2.val = v.2.val + 1
  | 1 => u.1.val = v.1.val + 1 ∧ u.2.val = v.2.val
  | 2 => v.1.val = u.1.val ∧ v.2.val = u.2.val + 1
  | _ => v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val

theorem isGridStep_symm {m : Nat} {u v : GridBlock m} {q : Quad}
    (h : IsGridStep u q v) : IsGridStep v (qOpp q) u := by
  rcases q with ⟨qv, hq⟩
  match qv with
  | 0 => unfold IsGridStep qOpp at *; dsimp only at *; omega
  | 1 => unfold IsGridStep qOpp at *; dsimp only at *; omega
  | 2 => unfold IsGridStep qOpp at *; dsimp only at *; omega
  | 3 => unfold IsGridStep qOpp at *; dsimp only at *; omega
  | _ + 4 => omega

theorem isGridStep_unique {m : Nat} {u v₁ v₂ : GridBlock m} {q : Quad}
    (h₁ : IsGridStep u q v₁) (h₂ : IsGridStep u q v₂) : v₁ = v₂ := by
  rcases q with ⟨qv, hq⟩
  match qv with
  | 0 =>
    unfold IsGridStep at h₁ h₂; dsimp only at h₁ h₂
    apply Prod.ext <;> apply Fin.ext <;> omega
  | 1 =>
    unfold IsGridStep at h₁ h₂; dsimp only at h₁ h₂
    apply Prod.ext <;> apply Fin.ext <;> omega
  | 2 =>
    unfold IsGridStep at h₁ h₂; dsimp only at h₁ h₂
    apply Prod.ext <;> apply Fin.ext <;> omega
  | 3 =>
    unfold IsGridStep at h₁ h₂; dsimp only at h₁ h₂
    apply Prod.ext <;> apply Fin.ext <;> omega
  | _ + 4 => omega

/-- Row offset (`0` for North half `NW=0, NE=1`; `1` for South half `SE=2, SW=3`). -/
def quadRowOff (q : Quad) : Nat :=
  match q.val with
  | 0 => 0
  | 1 => 0
  | _ => 1

/-- Column offset (`0` for West half `NW=0, SW=3`; `1` for East half `NE=1, SE=2`). -/
def quadColOff (q : Quad) : Nat :=
  match q.val with
  | 1 => 1
  | 2 => 1
  | _ => 0

/-- Map a `BlockCell (GridBlock m)` to pixel coordinates `(row, col)` on `{0, ..., 2m - 1}²`. -/
def cellCoords {m : Nat} (c : BlockCell (GridBlock m)) : Nat × Nat :=
  (2 * c.1.1.val + quadRowOff c.2, 2 * c.1.2.val + quadColOff c.2)

theorem cellCoords_bounds {m : Nat} (c : BlockCell (GridBlock m)) :
    (cellCoords c).1 < 2 * m ∧ (cellCoords c).2 < 2 * m := by
  have hr := c.1.1.isLt
  have hc := c.1.2.isLt
  rcases c with ⟨_, ⟨qv, hq⟩⟩
  match qv with
  | 0 => unfold cellCoords quadRowOff quadColOff; dsimp only; omega
  | 1 => unfold cellCoords quadRowOff quadColOff; dsimp only; omega
  | 2 => unfold cellCoords quadRowOff quadColOff; dsimp only; omega
  | 3 => unfold cellCoords quadRowOff quadColOff; dsimp only; omega
  | _ + 4 => omega

/-- Every open wall of `G` connects 4-adjacent grid blocks in the matching cardinal direction. -/
def GridLegalGraph {m : Nat} (G : BlockGraph (GridBlock m)) : Prop :=
  ∀ u q v, G.link u q = some v → IsGridStep u q v

/--
Every step of `nextCell G` on a `GridLegalGraph` moves by exact Manhattan distance `1`
on the `2m × 2m` cell grid (a legal 4-neighbor Snake move).
-/
theorem nextCell_manhattan_one {m : Nat} {G : BlockGraph (GridBlock m)}
    (hLegal : GridLegalGraph G) (c : BlockCell (GridBlock m)) :
    manhattan2D (cellCoords c) (cellCoords (nextCell G c)) = 1 := by
  rcases c with ⟨b, ⟨qv, hq⟩⟩
  unfold nextCell localTurn crossSwap
  dsimp only
  cases hlink : G.link b (qNext ⟨qv, hq⟩) with
  | none =>
    match qv with
    | 0 => unfold cellCoords quadRowOff quadColOff manhattan2D natDist qNext; dsimp only; omega
    | 1 => unfold cellCoords quadRowOff quadColOff manhattan2D natDist qNext; dsimp only; omega
    | 2 => unfold cellCoords quadRowOff quadColOff manhattan2D natDist qNext; dsimp only; omega
    | 3 => unfold cellCoords quadRowOff quadColOff manhattan2D natDist qNext; dsimp only; omega
    | _ + 4 => omega
  | some b' =>
    have hstep : IsGridStep b (qNext ⟨qv, hq⟩) b' := hLegal b (qNext ⟨qv, hq⟩) b' hlink
    match qv with
    | 0 =>
      unfold IsGridStep qNext at hstep; dsimp only at hstep
      unfold cellCoords quadRowOff quadColOff manhattan2D natDist qOpp qNext; dsimp only; omega
    | 1 =>
      unfold IsGridStep qNext at hstep; dsimp only at hstep
      unfold cellCoords quadRowOff quadColOff manhattan2D natDist qOpp qNext; dsimp only; omega
    | 2 =>
      unfold IsGridStep qNext at hstep; dsimp only at hstep
      unfold cellCoords quadRowOff quadColOff manhattan2D natDist qOpp qNext; dsimp only; omega
    | 3 =>
      unfold IsGridStep qNext at hstep; dsimp only at hstep
      unfold cellCoords quadRowOff quadColOff manhattan2D natDist qOpp qNext; dsimp only; omega
    | _ + 4 => omega

/-! ## Section 2: Concrete `R = 1` Master Layout (`Gamma_outer`, `T_core`, Ribs, `e_bridge`) -/

/-- Valid block-grid dimensions and margin for the `R = 1` T-capped layout. -/
def ValidMasterParams (m margin : Nat) : Prop :=
  1 ≤ margin ∧ 2 * margin + 1 < m

/-- The asymptotic condition `2 ≤ margin ∧ 4 * margin < m` implies `ValidMasterParams`. -/
theorem validMasterParams_of_four_mul {m margin : Nat}
    (hmargin : 2 ≤ margin) (hm : 4 * margin < m) : ValidMasterParams m margin :=
  ⟨by omega, by omega⟩

def cSpine (margin : Nat) : Nat := margin

def cTip (m margin : Nat) : Nat := m - 1 - margin

def yMid (m : Nat) : Nat := m / 2

theorem layout_bounds {m margin : Nat} (h : ValidMasterParams m margin) :
    1 ≤ cSpine margin ∧
    cSpine margin < cTip m margin ∧
    cTip m margin < m - 1 ∧
    margin < yMid m ∧
    yMid m ≤ m - 1 - margin ∧
    yMid m < m - 1 := by
  rcases h with ⟨hmarg, hm⟩
  unfold cSpine cTip yMid
  omega

/-- Outer perimeter ring `Gamma_outer` of `4(m - 1)` border blocks. -/
def Gamma_outer (m : Nat) (b : GridBlock m) : Prop :=
  b.1.val = 0 ∨ b.1.val = m - 1 ∨ b.2.val = 0 ∨ b.2.val = m - 1

instance instDecidableGammaOuter (m : Nat) : DecidablePred (Gamma_outer m) :=
  fun b => by unfold Gamma_outer; infer_instance

/--
Interior T-capped bar `T_core`:
- Horizontal bar `(y₀, c)` for `c_spine ≤ c ≤ c_tip`, plus
- Vertical T-caps `(r, c_spine)` and `(r, c_tip)` for `margin ≤ r ≤ m - 1 - margin`.
-/
def T_core (m margin : Nat) (b : GridBlock m) : Prop :=
  (b.1.val = yMid m ∧ cSpine margin ≤ b.2.val ∧ b.2.val ≤ cTip m margin) ∨
  ((b.2.val = cSpine margin ∨ b.2.val = cTip m margin) ∧
    margin ≤ b.1.val ∧ b.1.val ≤ m - 1 - margin)

instance instDecidableTCore (m margin : Nat) : DecidablePred (T_core m margin) :=
  fun b => by unfold T_core; infer_instance

theorem core_disjoint_outer {m margin : Nat} (h : ValidMasterParams m margin) :
    Disjoint (T_core m margin) (Gamma_outer m) := by
  have hbnd := layout_bounds h
  intro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ hCore hOut
  unfold T_core at hCore
  unfold Gamma_outer at hOut
  dsimp only at hCore hOut
  unfold cSpine cTip yMid at *
  omega

/-- Inner endpoint `(y₀, c_spine)` of the unique bridge edge `e_bridge` (inside `T_core`). -/
def coreBridgeInner (m margin : Nat) (h : ValidMasterParams m margin) : GridBlock m :=
  have hbnd := layout_bounds h
  (⟨yMid m, by omega⟩, ⟨cSpine margin, by omega⟩)

/-- Outer endpoint `(y₀, c_spine - 1)` of the unique bridge edge `e_bridge` (outside `T_core`). -/
def coreBridgeOuter (m margin : Nat) (h : ValidMasterParams m margin) : GridBlock m :=
  have hbnd := layout_bounds h
  (⟨yMid m, by omega⟩, ⟨cSpine margin - 1, by omega⟩)

theorem coreBridgeInner_in_core {m margin : Nat} (h : ValidMasterParams m margin) :
    T_core m margin (coreBridgeInner m margin h) := by
  have hbnd := layout_bounds h
  left
  unfold coreBridgeInner
  dsimp only
  exact ⟨rfl, Nat.le_refl _, Nat.le_of_lt hbnd.2.1⟩

theorem coreBridgeOuter_not_in_core {m margin : Nat} (h : ValidMasterParams m margin) :
    ¬ T_core m margin (coreBridgeOuter m margin h) := by
  have hbnd := layout_bounds h
  unfold T_core coreBridgeOuter
  dsimp only
  omega

/--
Parent-and-wall map `(p, q)` for all non-outer blocks in `T_master`:
`masterRibParentDir m margin h b = some (p, q)` means parent `p` steps across wall `q` to `b`.
-/
def masterRibParentDir (m margin : Nat) (h : ValidMasterParams m margin)
    (b : GridBlock m) : Option (GridBlock m × Quad) :=
  if hOut : Gamma_outer m b then
    none
  else if _hCore : T_core m margin b then
    if b.1.val = yMid m ∧ b.2.val = cSpine margin then
      -- Unique bridge edge `e_bridge`: `(y₀, c_spine - 1) --East(2)--> (y₀, c_spine)`
      some (coreBridgeOuter m margin h, ⟨2, by decide⟩)
    else if b.1.val = yMid m then
      -- Horizontal bar: `(y₀, c - 1) --East(2)--> (y₀, c)`
      some ((b.1, ⟨b.2.val - 1, by have := b.2.isLt; omega⟩), ⟨2, by decide⟩)
    else if hUp : b.1.val < yMid m then
      -- Upper T-cap: `(r + 1, c) --North(1)--> (r, c)`
      some ((⟨b.1.val + 1, by have := layout_bounds h; omega⟩, b.2), ⟨1, by decide⟩)
    else
      -- Lower T-cap: `(r - 1, c) --South(3)--> (r, c)`
      some ((⟨b.1.val - 1, by have := b.1.isLt; omega⟩, b.2), ⟨3, by decide⟩)
  else
    -- Straight perpendicular ribs toward `Gamma_outer`
    if b.2.val < cSpine margin then
      -- Left horizontal rib: `(r, c - 1) --East(2)--> (r, c)`
      some ((b.1, ⟨b.2.val - 1, by have := b.2.isLt; omega⟩), ⟨2, by decide⟩)
    else if cTip m margin < b.2.val then
      -- Right horizontal rib: `(r, c + 1) --West(0)--> (r, c)`
      some ((b.1, ⟨b.2.val + 1, by
        have := b.2.isLt; unfold Gamma_outer at hOut; omega⟩), ⟨0, by decide⟩)
    else if b.1.val < yMid m then
      -- Top vertical rib: `(r - 1, c) --South(3)--> (r, c)`
      some ((⟨b.1.val - 1, by have := b.1.isLt; omega⟩, b.2), ⟨3, by decide⟩)
    else
      -- Bottom vertical rib: `(r + 1, c) --North(1)--> (r, c)`
      some ((⟨b.1.val + 1, by
        have := b.1.isLt; unfold Gamma_outer at hOut; omega⟩, b.2), ⟨1, by decide⟩)

/-- Depth function for `masterRibTree`: `0` on `Gamma_outer`, `1 .. m/2` on ribs, `≥ m` on `T_core`. -/
def masterRibDepth (m margin : Nat) (b : GridBlock m) : Nat :=
  if Gamma_outer m b then
    0
  else if T_core m margin b then
    m + (b.2.val - cSpine margin) + natDist b.1.val (yMid m)
  else if b.2.val < cSpine margin then
    b.2.val
  else if cTip m margin < b.2.val then
    (m - 1) - b.2.val
  else if b.1.val < yMid m then
    b.1.val
  else
    (m - 1) - b.1.val

/-- Every non-core block in the `R = 1` layout has rib depth at most `m / 2`. -/
theorem master_rib_depth_le_half {m margin : Nat} (h : ValidMasterParams m margin)
    (b : GridBlock m) (hNotCore : ¬ T_core m margin b) :
    masterRibDepth m margin b ≤ m / 2 := by
  have hbnd := layout_bounds h
  rcases b with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  unfold masterRibDepth
  if hOut : Gamma_outer m (⟨r, hr⟩, ⟨c, hc⟩) then
    simp [hOut]
  else
    simp only [hOut, hNotCore, ↓reduceIte]
    unfold Gamma_outer at hOut
    unfold T_core at hNotCore
    dsimp only at hOut hNotCore
    unfold cSpine cTip yMid at *
    split
    · omega
    · split
      · omega
      · split <;> omega

theorem masterRibParentDir_step_and_depth {m margin : Nat} (h : ValidMasterParams m margin)
    {b p : GridBlock m} {q : Quad}
    (hpar : masterRibParentDir m margin h b = some (p, q)) :
    IsGridStep p q b ∧ masterRibDepth m margin p < masterRibDepth m margin b := by
  have hbnd := layout_bounds h
  rcases b with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  unfold masterRibParentDir at hpar
  if hOut : Gamma_outer m (⟨r, hr⟩, ⟨c, hc⟩) then
    simp [hOut] at hpar
  else
    have hr0 : 0 < r ∧ r < m - 1 := by
      unfold Gamma_outer at hOut; dsimp only at hOut; omega
    have hc0 : 0 < c ∧ c < m - 1 := by
      unfold Gamma_outer at hOut; dsimp only at hOut; omega
    rw [dif_neg hOut] at hpar
    if hCore : T_core m margin (⟨r, hr⟩, ⟨c, hc⟩) then
      rw [dif_pos hCore] at hpar
      have hc_range : cSpine margin ≤ c ∧ c ≤ cTip m margin := by
        unfold T_core at hCore; dsimp only at hCore; omega
      if hBridge : r = yMid m ∧ c = cSpine margin then
        rw [if_pos hBridge] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        constructor
        · unfold IsGridStep coreBridgeOuter
          dsimp only
          exact ⟨hBridge.1, by omega⟩
        · have hNotCoreP := coreBridgeOuter_not_in_core h
          have hp_le := master_rib_depth_le_half h (coreBridgeOuter m margin h) hNotCoreP
          have hRhs : masterRibDepth m margin (⟨r, hr⟩, ⟨c, hc⟩) =
              m + (c - cSpine margin) + natDist r (yMid m) := by
            unfold masterRibDepth
            simp only [hOut, hCore, ↓reduceIte]
          rw [hRhs]
          unfold natDist
          omega
      else if hBar : r = yMid m then
        rw [if_neg hBridge, if_pos hBar] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        have hc_gt : cSpine margin < c := by omega
        have hpCore : T_core m margin (⟨r, hr⟩, ⟨c - 1, by omega⟩) := by
          left; dsimp only; exact ⟨hBar, by omega, by omega⟩
        have hpNotOut : ¬ Gamma_outer m (⟨r, hr⟩, ⟨c - 1, by omega⟩) :=
          core_disjoint_outer h _ hpCore
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨rfl, by omega⟩
        · unfold masterRibDepth
          simp only [hpNotOut, hpCore, hOut, hCore, ↓reduceIte, natDist]
          omega
      else if hUp : r < yMid m then
        rw [if_neg hBridge, if_neg hBar, dif_pos hUp] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        have hCap : (c = cSpine margin ∨ c = cTip m margin) ∧ margin ≤ r := by
          unfold T_core at hCore; dsimp only at hCore; omega
        have hpCore : T_core m margin (⟨r + 1, by omega⟩, ⟨c, hc⟩) := by
          right; dsimp only; exact ⟨hCap.1, by omega, by omega⟩
        have hpNotOut : ¬ Gamma_outer m (⟨r + 1, by omega⟩, ⟨c, hc⟩) :=
          core_disjoint_outer h _ hpCore
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨rfl, rfl⟩
        · unfold masterRibDepth
          simp only [hpNotOut, hpCore, hOut, hCore, ↓reduceIte, natDist]
          omega
      else
        rw [if_neg hBridge, if_neg hBar, dif_neg hUp] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        have hr_gt : yMid m < r := by omega
        have hCap : (c = cSpine margin ∨ c = cTip m margin) ∧ r ≤ m - 1 - margin := by
          unfold T_core at hCore; dsimp only at hCore; omega
        have hpCore : T_core m margin (⟨r - 1, by omega⟩, ⟨c, hc⟩) := by
          right; dsimp only; exact ⟨hCap.1, by omega, by omega⟩
        have hpNotOut : ¬ Gamma_outer m (⟨r - 1, by omega⟩, ⟨c, hc⟩) :=
          core_disjoint_outer h _ hpCore
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨by omega, rfl⟩
        · unfold masterRibDepth
          simp only [hpNotOut, hpCore, hOut, hCore, ↓reduceIte, natDist]
          omega
    else
      rw [dif_neg hCore] at hpar
      if hLeft : c < cSpine margin then
        rw [if_pos hLeft] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨rfl, by omega⟩
        · have hpNotCore : ¬ T_core m margin (⟨r, hr⟩, ⟨c - 1, by omega⟩) := by
            unfold T_core; dsimp only; omega
          unfold masterRibDepth
          if hpOut : Gamma_outer m (⟨r, hr⟩, ⟨c - 1, by omega⟩) then
            simp only [hpOut, hOut, hCore, hLeft, ↓reduceIte]; omega
          else
            have hpLeft : c - 1 < cSpine margin := by omega
            simp only [hpOut, hpNotCore, hpLeft, hOut, hCore, hLeft, ↓reduceIte]; omega
      else if hRight : cTip m margin < c then
        rw [if_neg hLeft, if_pos hRight] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨rfl, rfl⟩
        · have hpNotCore : ¬ T_core m margin (⟨r, hr⟩, ⟨c + 1, by omega⟩) := by
            unfold T_core; dsimp only; omega
          unfold masterRibDepth
          if hpOut : Gamma_outer m (⟨r, hr⟩, ⟨c + 1, by omega⟩) then
            simp only [hpOut, hOut, hCore, hLeft, hRight, ↓reduceIte]; omega
          else
            have hpNotLeft : ¬ (c + 1 < cSpine margin) := by omega
            have hpRight : cTip m margin < c + 1 := by omega
            simp only [hpOut, hpNotCore, hpNotLeft, hpRight, hOut, hCore, hLeft, hRight, ↓reduceIte]; omega
      else if hTop : r < yMid m then
        rw [if_neg hLeft, if_neg hRight, if_pos hTop] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨by omega, rfl⟩
        · have hpNotCore : ¬ T_core m margin (⟨r - 1, by omega⟩, ⟨c, hc⟩) := by
            intro hpC
            apply hCore
            unfold T_core at hpC ⊢
            dsimp only at hpC ⊢
            omega
          unfold masterRibDepth
          if hpOut : Gamma_outer m (⟨r - 1, by omega⟩, ⟨c, hc⟩) then
            simp only [hpOut, hOut, hCore, hLeft, hRight, hTop, ↓reduceIte]; omega
          else
            have hpTop : r - 1 < yMid m := by omega
            simp only [hpOut, hpNotCore, hLeft, hRight, hpTop, hOut, hCore, hTop, ↓reduceIte]; omega
      else
        rw [if_neg hLeft, if_neg hRight, if_neg hTop] at hpar
        injection hpar with hpq
        rcases Prod.mk.inj hpq with ⟨hp, hq⟩
        subst hp; subst hq
        have hr_gt : yMid m < r := by
          unfold T_core at hCore; dsimp only at hCore; omega
        constructor
        · unfold IsGridStep; dsimp only; exact ⟨rfl, rfl⟩
        · have hpNotCore : ¬ T_core m margin (⟨r + 1, by omega⟩, ⟨c, hc⟩) := by
            intro hpC
            apply hCore
            unfold T_core at hpC ⊢
            dsimp only at hpC ⊢
            omega
          unfold masterRibDepth
          if hpOut : Gamma_outer m (⟨r + 1, by omega⟩, ⟨c, hc⟩) then
            simp only [hpOut, hOut, hCore, hLeft, hRight, hTop, ↓reduceIte]; omega
          else
            have hpNotTop : ¬ (r + 1 < yMid m) := by omega
            simp only [hpOut, hpNotCore, hLeft, hRight, hpNotTop, hOut, hCore, hTop, ↓reduceIte]; omega

theorem masterRib_core_downward {m margin : Nat} (h : ValidMasterParams m margin)
    (v child : GridBlock m)
    (hvCore : T_core m margin v)
    (hPar : (masterRibParentDir m margin h child).map Prod.fst = some v) :
    T_core m margin child := by
  cases hp : masterRibParentDir m margin h child with
  | none => rw [hp] at hPar; nomatch hPar
  | some pq =>
    rcases pq with ⟨p, q⟩
    rw [hp] at hPar
    injection hPar with hpv
    subst hpv
    have ⟨_, hlt⟩ := masterRibParentDir_step_and_depth h hp
    have hvNotOut : ¬ Gamma_outer m p := core_disjoint_outer h p hvCore
    have hvDepthGe : m ≤ masterRibDepth m margin p := by
      unfold masterRibDepth
      simp only [hvNotOut, hvCore, ↓reduceIte]
      omega
    cases Classical.em (T_core m margin child) with
    | inl hYes => exact hYes
    | inr hNo =>
      have hChildLe := master_rib_depth_le_half h child hNo
      have hbnd := layout_bounds h
      omega

/--
**Main Concrete `RibTree` Instantiation (`masterRibTree`)**:
Instantiates `RibTree (GridBlock m)` for the `R = 1` T-capped master layout for
EVERY valid `m` and `margin` (`1 ≤ margin`, `2 * margin + 1 < m`).
-/
def masterRibTree (m margin : Nat) (h : ValidMasterParams m margin) :
    RibTree (GridBlock m) where
  outer  := Gamma_outer m
  core   := T_core m margin
  parent := fun b => (masterRibParentDir m margin h b).map Prod.fst
  depth  := masterRibDepth m margin
  outer_root := fun v hOut => by
    unfold masterRibParentDir
    simp [hOut]
  non_outer_has_parent := fun v hNotOut => by
    dsimp only
    unfold masterRibParentDir
    rw [dif_neg hNotOut]
    if hCore : T_core m margin v then
      rw [dif_pos hCore]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩
    else
      rw [dif_neg hCore]
      split
      · exact ⟨_, rfl⟩
      · split
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩
  parent_depth_lt := fun v p hPar => by
    dsimp only at hPar
    cases hp : masterRibParentDir m margin h v with
    | none => rw [hp] at hPar; nomatch hPar
    | some pq =>
      rw [hp] at hPar
      injection hPar with heq
      subst heq
      exact (masterRibParentDir_step_and_depth h hp).2
  core_downward := masterRib_core_downward h

/--
**Unique Bridge Edge Theorem (`master_unique_bridge_edge`)**:
`e_bridge = {(y₀, c_spine - 1), (y₀, c_spine)}` is the UNIQUE parent-child edge
in `T_master` crossing between `T_core` and `V \ T_core`.
-/
theorem master_unique_bridge_edge {m margin : Nat} (h : ValidMasterParams m margin)
    (b p : GridBlock m)
    (hbCore : T_core m margin b)
    (hPar : (masterRibTree m margin h).parent b = some p) :
    ¬ T_core m margin p ↔
      (b = coreBridgeInner m margin h ∧ p = coreBridgeOuter m margin h) := by
  have hbnd := layout_bounds h
  have hbNotOut : ¬ Gamma_outer m b := core_disjoint_outer h b hbCore
  rcases b with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  change (masterRibParentDir m margin h (⟨r, hr⟩, ⟨c, hc⟩)).map Prod.fst = some p at hPar
  unfold masterRibParentDir at hPar
  rw [dif_neg hbNotOut, dif_pos hbCore] at hPar
  constructor
  · intro hpNotCore
    if hBridge : r = yMid m ∧ c = cSpine margin then
      rw [if_pos hBridge] at hPar
      injection hPar with hp_eq
      refine ⟨?_, hp_eq.symm⟩
      unfold coreBridgeInner
      apply Prod.ext <;> apply Fin.ext
      · exact hBridge.1
      · exact hBridge.2
    else if hBar : r = yMid m then
      rw [if_neg hBridge, if_pos hBar] at hPar
      injection hPar with hp_eq
      subst hp_eq
      have hc_range : cSpine margin < c ∧ c ≤ cTip m margin := by
        unfold T_core at hbCore; dsimp only at hbCore; omega
      have hpInCore : T_core m margin (⟨r, hr⟩, ⟨c - 1, by omega⟩) := by
        left; dsimp only; exact ⟨hBar, by omega, by omega⟩
      exact False.elim (hpNotCore hpInCore)
    else if hUp : r < yMid m then
      rw [if_neg hBridge, if_neg hBar, dif_pos hUp] at hPar
      injection hPar with hp_eq
      subst hp_eq
      have hCap : (c = cSpine margin ∨ c = cTip m margin) ∧ margin ≤ r := by
        unfold T_core at hbCore; dsimp only at hbCore; omega
      have hpInCore : T_core m margin (⟨r + 1, by omega⟩, ⟨c, hc⟩) := by
        right; dsimp only; exact ⟨hCap.1, by omega, by omega⟩
      exact False.elim (hpNotCore hpInCore)
    else
      rw [if_neg hBridge, if_neg hBar, dif_neg hUp] at hPar
      injection hPar with hp_eq
      subst hp_eq
      have hCap : (c = cSpine margin ∨ c = cTip m margin) ∧ r ≤ m - 1 - margin := by
        unfold T_core at hbCore; dsimp only at hbCore; omega
      have hpInCore : T_core m margin (⟨r - 1, by omega⟩, ⟨c, hc⟩) := by
        right; dsimp only; exact ⟨hCap.1, by omega, by omega⟩
      exact False.elim (hpNotCore hpInCore)
  · rintro ⟨_, rfl⟩
    exact coreBridgeOuter_not_in_core h

/-! ## Section 3: Full Spanning Tree `T_master` & Pruned `T_master \ U` Cycle (Lemma 2.1) -/

/-- Global root `(0, m - 1)` of `T_master` on `Gamma_outer`. -/
def masterRoot (m : Nat) {margin : Nat} (h : ValidMasterParams m margin) : GridBlock m :=
  have hbnd := layout_bounds h
  (⟨0, by omega⟩, ⟨m - 1, by omega⟩)

theorem masterRoot_in_outer {m margin : Nat} (h : ValidMasterParams m margin) :
    Gamma_outer m (masterRoot m h) :=
  Or.inl rfl

/--
Spanning-tree parent-and-wall map on `Gamma_outer` tracing the CCW border path
of `4(m - 1) - 1` edges rooted at `masterRoot = (0, m - 1)`.
-/
def outerPathParentDir (m : Nat) {margin : Nat} (h : ValidMasterParams m margin)
    (b : GridBlock m) : Option (GridBlock m × Quad) :=
  have _hbnd := layout_bounds h
  if b.1.val = 0 then
    if hcm : b.2.val = m - 1 then
      none
    else
      -- Top border: `(0, c + 1) --West(0)--> (0, c)`
      some ((⟨0, by omega⟩, ⟨b.2.val + 1, by have := b.2.isLt; omega⟩), ⟨0, by decide⟩)
  else if b.2.val = 0 then
    -- Left border (`r ≥ 1`): `(r - 1, 0) --South(3)--> (r, 0)`
    some ((⟨b.1.val - 1, by have := b.1.isLt; omega⟩, ⟨0, by omega⟩), ⟨3, by decide⟩)
  else if hrm : b.1.val = m - 1 then
    -- Bottom border (`c ≥ 1`): `(m - 1, c - 1) --East(2)--> (m, c)`
    some ((⟨m - 1, by omega⟩, ⟨b.2.val - 1, by have := b.2.isLt; omega⟩), ⟨2, by decide⟩)
  else
    -- Right border (`1 ≤ r ≤ m - 2`, `c = m - 1`): `(r + 1, m - 1) --North(1)--> (r, m - 1)`
    some ((⟨b.1.val + 1, by have := b.1.isLt; omega⟩, ⟨m - 1, by omega⟩), ⟨1, by decide⟩)

/-- Strict depth along the CCW `Gamma_outer` path (`0` at `(0, m - 1)` up to `4(m - 1) - 1`). -/
def outerPathDepth (m : Nat) (b : GridBlock m) : Nat :=
  if b.1.val = 0 then
    (m - 1) - b.2.val
  else if b.2.val = 0 then
    (m - 1) + b.1.val
  else if b.1.val = m - 1 then
    2 * (m - 1) + b.2.val
  else
    3 * (m - 1) + ((m - 1) - b.1.val)

theorem outerPathDepth_lt_four_m {m margin : Nat} (h : ValidMasterParams m margin)
    (b : GridBlock m) : outerPathDepth m b < 4 * m := by
  have hbnd := layout_bounds h
  have hr := b.1.isLt
  have hc := b.2.isLt
  unfold outerPathDepth
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem outerPathParentDir_valid {m margin : Nat} (h : ValidMasterParams m margin)
    {b : GridBlock m} (hOut : Gamma_outer m b) (hne : b ≠ masterRoot m h) :
    ∃ p q, outerPathParentDir m h b = some (p, q) ∧
      Gamma_outer m p ∧ IsGridStep p q b ∧
      outerPathDepth m p < outerPathDepth m b := by
  have hbnd := layout_bounds h
  rcases b with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  unfold outerPathParentDir
  if hr0 : r = 0 then
    have hcm : c ≠ m - 1 := by
      intro hce
      apply hne
      unfold masterRoot
      apply Prod.ext <;> apply Fin.ext <;> dsimp only
      · exact hr0
      · exact hce
    dsimp only
    rw [if_pos hr0, dif_neg hcm]
    refine ⟨_, _, rfl, Or.inl rfl, ?_, ?_⟩
    · unfold IsGridStep; dsimp only; exact ⟨hr0.symm, rfl⟩
    · unfold outerPathDepth; dsimp only; simp [hr0]; omega
  else if hc0 : c = 0 then
    dsimp only
    rw [if_neg hr0, if_pos hc0]
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · unfold Gamma_outer; dsimp only; omega
    · unfold IsGridStep; dsimp only; exact ⟨by omega, hc0⟩
    · unfold outerPathDepth
      dsimp only
      if hr1 : r - 1 = 0 then
        simp [hr1, hr0, hc0]; omega
      else
        simp [hr1, hr0, hc0]; omega
  else if hrm : r = m - 1 then
    dsimp only
    rw [if_neg hr0, if_neg hc0, dif_pos hrm]
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · unfold Gamma_outer; dsimp only; omega
    · unfold IsGridStep; dsimp only; exact ⟨hrm, by omega⟩
    · unfold outerPathDepth
      dsimp only
      have hm1_ne0 : m - 1 ≠ 0 := by omega
      if hc1 : c - 1 = 0 then
        simp [hm1_ne0, hc1, hr0, hc0, hrm]; omega
      else
        simp [hm1_ne0, hc1, hr0, hc0, hrm]; omega
  else
    have hcm : c = m - 1 := by
      unfold Gamma_outer at hOut; dsimp only at hOut; omega
    dsimp only
    rw [if_neg hr0, if_neg hc0, dif_neg hrm]
    refine ⟨_, _, rfl, ?_, ?_, ?_⟩
    · unfold Gamma_outer; dsimp only; omega
    · unfold IsGridStep; dsimp only; exact ⟨rfl, hcm.symm⟩
    · unfold outerPathDepth
      dsimp only
      have hrp_ne0 : r + 1 ≠ 0 := by omega
      have hm1_ne0 : m - 1 ≠ 0 := by omega
      if hrp_m : r + 1 = m - 1 then
        simp [hrp_ne0, hm1_ne0, hrp_m, hr0, hc0, hrm]; omega
      else
        simp [hrp_ne0, hm1_ne0, hrp_m, hr0, hc0, hrm]; omega

/-- Global spanning-tree parent map of `T_master` (combining `Gamma_outer` CCW path and `masterRibTree`). -/
def masterSpanParent (m margin : Nat) (h : ValidMasterParams m margin)
    (b : GridBlock m) : Option (GridBlock m × Quad) :=
  if Gamma_outer m b then
    outerPathParentDir m h b
  else
    masterRibParentDir m margin h b

/-- Global spanning-tree depth function strictly increasing on every edge of `T_master`. -/
def masterSpanDepth (m margin : Nat) (b : GridBlock m) : Nat :=
  if Gamma_outer m b then
    outerPathDepth m b
  else
    4 * m + masterRibDepth m margin b

theorem masterSpanParent_root {m margin : Nat} (h : ValidMasterParams m margin) :
    masterSpanParent m margin h (masterRoot m h) = none := by
  unfold masterSpanParent
  rw [if_pos (masterRoot_in_outer h)]
  unfold outerPathParentDir masterRoot
  simp

theorem masterSpanDepth_root {m margin : Nat} (h : ValidMasterParams m margin) :
    masterSpanDepth m margin (masterRoot m h) = 0 := by
  unfold masterSpanDepth
  rw [if_pos (masterRoot_in_outer h)]
  unfold outerPathDepth masterRoot
  simp

theorem masterSpanParent_step {m margin : Nat} (h : ValidMasterParams m margin)
    {b : GridBlock m} (hne : b ≠ masterRoot m h) :
    ∃ p q, masterSpanParent m margin h b = some (p, q) ∧
      IsGridStep p q b ∧
      masterSpanDepth m margin p < masterSpanDepth m margin b := by
  unfold masterSpanParent
  if hOut : Gamma_outer m b then
    rw [if_pos hOut]
    obtain ⟨p, q, hpq, hpOut, hStep, hDepth⟩ := outerPathParentDir_valid h hOut hne
    refine ⟨p, q, hpq, hStep, ?_⟩
    unfold masterSpanDepth
    simp only [hpOut, hOut, ↓reduceIte]
    exact hDepth
  else
    rw [if_neg hOut]
    obtain ⟨p₀, hp₀⟩ := (masterRibTree m margin h).non_outer_has_parent b hOut
    change (masterRibParentDir m margin h b).map Prod.fst = some p₀ at hp₀
    cases hp : masterRibParentDir m margin h b with
    | none => rw [hp] at hp₀; nomatch hp₀
    | some pq =>
      rcases pq with ⟨p, q⟩
      have ⟨hStep, hRibLt⟩ := masterRibParentDir_step_and_depth h hp
      refine ⟨p, q, rfl, hStep, ?_⟩
      unfold masterSpanDepth
      if hpOut : Gamma_outer m p then
        simp only [hpOut, hOut, ↓reduceIte]
        have hlt4 := outerPathDepth_lt_four_m h p
        omega
      else
        simp only [hpOut, hOut, ↓reduceIte]
        omega

theorem masterSpanParent_grid_step {m margin : Nat} (h : ValidMasterParams m margin)
    {b p : GridBlock m} {q : Quad}
    (hpar : masterSpanParent m margin h b = some (p, q)) :
    IsGridStep p q b ∧ masterSpanDepth m margin p < masterSpanDepth m margin b := by
  if hbr : b = masterRoot m h then
    rw [hbr, masterSpanParent_root h] at hpar
    nomatch hpar
  else
    obtain ⟨p', q', hp', hStep, hLt⟩ := masterSpanParent_step h hbr
    rw [hpar] at hp'
    injection hp' with heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hStep, hLt⟩

/-! ### Finite Enumeration of `Fin m` and `GridBlock m = Fin m × Fin m` -/

/-- List `[⟨0, _⟩, ⟨1, _⟩, ..., ⟨k - 1, _⟩]` of the first `k` elements of `Fin m` (`k ≤ m`). -/
def finPrefix (m : Nat) : ∀ (k : Nat), k ≤ m → List (Fin m)
  | 0,     _  => []
  | k + 1, hk => ⟨k, hk⟩ :: finPrefix m k (Nat.le_of_lt hk)

theorem finPrefix_length (m : Nat) :
    ∀ (k : Nat) (hk : k ≤ m), (finPrefix m k hk).length = k
  | 0,     _  => rfl
  | k + 1, hk => by
    show (finPrefix m k (Nat.le_of_lt hk)).length + 1 = k + 1
    rw [finPrefix_length m k (Nat.le_of_lt hk)]

theorem mem_finPrefix_iff (m : Nat) :
    ∀ (k : Nat) (hk : k ≤ m) (i : Fin m), i ∈ finPrefix m k hk ↔ i.val < k
  | 0, _, i => by simp [finPrefix]
  | k + 1, hk, i => by
    simp only [finPrefix, List.mem_cons]
    rw [mem_finPrefix_iff m k (Nat.le_of_lt hk) i]
    constructor
    · intro h
      cases h with
      | inl heq => subst heq; exact Nat.lt_succ_self k
      | inr hlt => exact Nat.lt_trans hlt (Nat.lt_succ_self k)
    · intro hlt
      if hik : i.val = k then
        left
        apply Fin.ext
        exact hik
      else
        right
        omega

theorem nodup_finPrefix (m : Nat) :
    ∀ (k : Nat) (hk : k ≤ m), ListNodup (finPrefix m k hk)
  | 0,     _  => ListNodup.nil
  | k + 1, hk => by
    refine ListNodup.cons ?_ (nodup_finPrefix m k (Nat.le_of_lt hk))
    intro hmem
    have hlt := (mem_finPrefix_iff m k (Nat.le_of_lt hk) ⟨k, hk⟩).mp hmem
    exact Nat.lt_irrefl k hlt

def allFin (m : Nat) : List (Fin m) :=
  finPrefix m m (Nat.le_refl m)

theorem allFin_length (m : Nat) : (allFin m).length = m :=
  finPrefix_length m m (Nat.le_refl m)

theorem mem_allFin (m : Nat) (i : Fin m) : i ∈ allFin m :=
  (mem_finPrefix_iff m m (Nat.le_refl m) i).mpr i.isLt

theorem nodup_allFin (m : Nat) : ListNodup (allFin m) :=
  nodup_finPrefix m m (Nat.le_refl m)

/-- Cartesian product of two lists. -/
def listProduct {α β : Type} : List α → List β → List (α × β)
  | [],      _  => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ listProduct as bs

theorem listProduct_length {α β : Type} :
    ∀ (as : List α) (bs : List β), (listProduct as bs).length = as.length * bs.length
  | [],      _  => by simp [listProduct]
  | _ :: as, bs => by
    simp only [listProduct, List.length_append, List.length_map, List.length_cons]
    rw [listProduct_length as bs, Nat.succ_mul, Nat.add_comm]

theorem mem_listProduct_iff {α β : Type} :
    ∀ (as : List α) (bs : List β) (p : α × β),
      p ∈ listProduct as bs ↔ (p.1 ∈ as ∧ p.2 ∈ bs)
  | [], _, _ => by simp [listProduct]
  | a :: as, bs, ⟨x, y⟩ => by
    simp only [listProduct, List.mem_append, List.mem_map, List.mem_cons]
    rw [mem_listProduct_iff as bs (x, y)]
    dsimp only
    constructor
    · intro h
      cases h with
      | inl hmap =>
        rcases hmap with ⟨b, hb, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨Or.inl rfl, hb⟩
      | inr hrest =>
        exact ⟨Or.inr hrest.1, hrest.2⟩
    · rintro ⟨hx, hy⟩
      cases hx with
      | inl hxa => subst hxa; exact Or.inl ⟨y, hy, rfl⟩
      | inr hxas => exact Or.inr ⟨hxas, hy⟩

private theorem nodup_map_pair {α β : Type} (a : α) :
    ∀ {bs : List β}, ListNodup bs → ListNodup (bs.map (fun b => (a, b)))
  | [], _ => ListNodup.nil
  | b :: bs, ListNodup.cons hb hbs => by
    simp only [List.map]
    refine ListNodup.cons ?_ (nodup_map_pair a hbs)
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b', hb', heq⟩
    rcases Prod.mk.inj heq with ⟨_, rfl⟩
    exact hb hb'

private theorem nodup_append_of_disjoint {α : Type} :
    ∀ {xs ys : List α}, ListNodup xs → ListNodup ys →
      (∀ x, x ∈ xs → x ∉ ys) → ListNodup (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, ListNodup.cons hx hxs, hys, hdisj => by
    simp only [List.cons_append]
    refine ListNodup.cons ?_ (nodup_append_of_disjoint hxs hys (fun z hz => hdisj z (List.Mem.tail x hz)))
    rw [List.mem_append]
    intro hmem
    cases hmem with
    | inl h1 => exact hx h1
    | inr h2 => exact hdisj x (List.Mem.head xs) h2

theorem nodup_listProduct {α β : Type} :
    ∀ {as : List α} {bs : List β}, ListNodup as → ListNodup bs → ListNodup (listProduct as bs)
  | [], _, _, _ => ListNodup.nil
  | a :: as, bs, ListNodup.cons ha has, hbs => by
    unfold listProduct
    apply nodup_append_of_disjoint (nodup_map_pair a hbs) (nodup_listProduct has hbs)
    intro p hp_map hp_rest
    rw [List.mem_map] at hp_map
    rcases hp_map with ⟨b, _, rfl⟩
    have hp_as := (mem_listProduct_iff as bs (a, b)).mp hp_rest
    exact ha hp_as.1

/-- Duplicate-free enumeration of all `m * m` blocks in `GridBlock m = Fin m × Fin m`. -/
def allGridBlocks (m : Nat) : List (GridBlock m) :=
  listProduct (allFin m) (allFin m)

theorem allGridBlocks_length (m : Nat) : (allGridBlocks m).length = m * m := by
  unfold allGridBlocks
  rw [listProduct_length, allFin_length]

theorem mem_allGridBlocks (m : Nat) (b : GridBlock m) : b ∈ allGridBlocks m :=
  (mem_listProduct_iff _ _ b).mpr ⟨mem_allFin m b.1, mem_allFin m b.2⟩

theorem nodup_allGridBlocks (m : Nat) : ListNodup (allGridBlocks m) :=
  nodup_listProduct (nodup_allFin m) (nodup_allFin m)

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, ListNodup xs → ListNodup (xs.filter p)
  | [], _ => ListNodup.nil
  | x :: xs, ListNodup.cons hx hxs => by
    simp only [List.filter]
    cases hp : p x with
    | false => exact nodup_filter p hxs
    | true =>
      refine ListNodup.cons ?_ (nodup_filter p hxs)
      intro hmem
      rw [List.mem_filter] at hmem
      exact hx hmem.1

/-! ### `ParentTreeSpec` & Hamiltonian `SimpleCycle` for `T_master` and `T_master \ U` -/

theorem master_wall_unique {m margin : Nat} (h : ValidMasterParams m margin)
    (b₁ b₂ p : GridBlock m) (q : Quad)
    (h₁ : masterSpanParent m margin h b₁ = some (p, q))
    (h₂ : masterSpanParent m margin h b₂ = some (p, q)) : b₁ = b₂ :=
  isGridStep_unique
    (masterSpanParent_grid_step h h₁).1
    (masterSpanParent_grid_step h h₂).1

theorem master_wall_avail {m margin : Nat} (h : ValidMasterParams m margin)
    (b c p : GridBlock m) (q : Quad)
    (hb : masterSpanParent m margin h b = some (p, q)) :
    masterSpanParent m margin h c ≠ some (b, qOpp q) := by
  intro hc
  have ⟨hStepPB, hLtPB⟩ := masterSpanParent_grid_step h hb
  have ⟨hStepBC, hLtBC⟩ := masterSpanParent_grid_step h hc
  have hStepBP : IsGridStep b (qOpp q) p := isGridStep_symm hStepPB
  have hcp : c = p := isGridStep_unique hStepBC hStepBP
  subst hcp
  omega

/-- Duplicate-free list of blocks outside `U` (`V \ U`). -/
def blocksOutside (m : Nat) (U : BlockSet (GridBlock m)) [DecidablePred U] :
    List (GridBlock m) :=
  (allGridBlocks m).filter (fun b => !decide (U b))

theorem mem_blocksOutside_iff {m : Nat} (U : BlockSet (GridBlock m)) [DecidablePred U]
    (b : GridBlock m) : b ∈ blocksOutside m U ↔ ¬ U b := by
  unfold blocksOutside
  simp [mem_allGridBlocks]

theorem nodup_blocksOutside (m : Nat) (U : BlockSet (GridBlock m)) [DecidablePred U] :
    ListNodup (blocksOutside m U) :=
  nodup_filter _ (nodup_allGridBlocks m)

/--
**Concrete Pruned Spanning Tree (`complementParentTreeSpec`)**:
For any `RibConvex`, `CoreConsistent` set `U` disjoint from `Gamma_outer`, `T_master \ U`
is a finite `ParentTreeSpec` on `blocksOutside m U`!
-/
def complementParentTreeSpec (m margin : Nat) (h : ValidMasterParams m margin)
    (U : BlockSet (GridBlock m)) [DecidablePred U]
    (hConv : (masterRibTree m margin h).RibConvex U)
    (hCore : (masterRibTree m margin h).CoreConsistent U)
    (hOuter : Disjoint U (Gamma_outer m)) :
    ParentTreeSpec (GridBlock m) where
  bs       := blocksOutside m U
  nodup    := nodup_blocksOutside m U
  root     := masterRoot m h
  root_mem := (mem_blocksOutside_iff U _).mpr
    (fun hUr => hOuter (masterRoot m h) hUr (masterRoot_in_outer h))
  par      := masterSpanParent m margin h
  depth    := masterSpanDepth m margin
  root_par   := masterSpanParent_root h
  root_depth := masterSpanDepth_root h
  non_root_par := fun b hb hbr => by
    have hNotU : ¬ U b := (mem_blocksOutside_iff U b).mp hb
    obtain ⟨p, q, hpq, _, hLt⟩ := masterSpanParent_step h hbr
    have hpNotU : ¬ U p := by
      unfold masterSpanParent at hpq
      if hbOut : Gamma_outer m b then
        rw [if_pos hbOut] at hpq
        obtain ⟨p', q', hpq', hpOut, _, _⟩ := outerPathParentDir_valid h hbOut hbr
        rw [hpq] at hpq'
        injection hpq' with heq
        rcases Prod.mk.inj heq with ⟨rfl, _⟩
        exact fun hUp => hOuter p hUp hpOut
      else
        rw [if_neg hbOut] at hpq
        have hRibPar : (masterRibTree m margin h).parent b = some p := by
          show (masterRibParentDir m margin h b).map Prod.fst = some p
          rw [hpq]
          rfl
        exact (masterRibTree m margin h).parent_stays_outside hConv hCore hNotU hRibPar
    exact ⟨p, q, hpq, (mem_blocksOutside_iff U p).mpr hpNotU, hLt⟩
  wall_unique := fun b₁ _ b₂ _ p q h₁ h₂ => master_wall_unique h b₁ b₂ p q h₁ h₂
  wall_avail  := fun b _ c _ p q hb => master_wall_avail h b c p q hb

theorem complementGraph_gridLegal {m margin : Nat} (h : ValidMasterParams m margin)
    (U : BlockSet (GridBlock m)) [DecidablePred U]
    (hConv : (masterRibTree m margin h).RibConvex U)
    (hCore : (masterRibTree m margin h).CoreConsistent U)
    (hOuter : Disjoint U (Gamma_outer m)) :
    GridLegalGraph (complementParentTreeSpec m margin h U hConv hCore hOuter).toBlockGraph := by
  have hAux : ∀ (T : ParentTreeSpec (GridBlock m)),
      T.par = masterSpanParent m margin h → GridLegalGraph T.toBlockGraph := by
    intro T hTpar u q v hlink
    dsimp only [ParentTreeSpec.toBlockGraph] at hlink
    if hu : u ∈ T.bs then
      rw [if_pos hu] at hlink
      cases hf : findChildAtWall T.par u q T.bs with
      | some c =>
        rw [hf] at hlink
        injection hlink with hcv
        subst hcv
        have ⟨_, hpar⟩ :=
          (findChildAtWall_some_iff
            (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ u q) c).mp hf
        rw [hTpar] at hpar
        exact (masterSpanParent_grid_step h hpar).1
      | none =>
        rw [hf] at hlink
        dsimp only at hlink
        cases hpu : T.par u with
        | none => rw [hpu] at hlink; nomatch hlink
        | some pq =>
          rcases pq with ⟨p, q₀⟩
          rw [hpu] at hlink
          dsimp only at hlink
          if hcond : q = qOpp q₀ ∧ p ∈ T.bs then
            rw [if_pos hcond] at hlink
            injection hlink with hpv
            subst hpv
            rw [hcond.1]
            rw [hTpar] at hpu
            exact isGridStep_symm (masterSpanParent_grid_step h hpu).1
          else
            rw [if_neg hcond] at hlink
            nomatch hlink
    else
      rw [if_neg hu] at hlink
      nomatch hlink
  exact hAux _ rfl

/--
**Lemma 2.1 (`master_complement_cycle`)**:
For every valid `(m, margin)` and every `RibConvex`, `CoreConsistent` set `U` disjoint
from `Gamma_outer`, `T_master \ U` induces a SINGLE Hamiltonian `IsCycle` of exact length
`4 * |V \ U|` visiting the exact cells `{c : BlockCell (GridBlock m) | ¬ U c.1}`, with
every step moving by 4-neighbor Manhattan distance `1` on the `2m × 2m` cell grid!
-/
theorem master_complement_cycle {m margin : Nat} (h : ValidMasterParams m margin)
    (U : BlockSet (GridBlock m)) [DecidablePred U]
    (hConv : (masterRibTree m margin h).RibConvex U)
    (hCore : (masterRibTree m margin h).CoreConsistent U)
    (hOuter : Disjoint U (Gamma_outer m)) :
    let T := complementParentTreeSpec m margin h U hConv hCore hOuter
    let G := T.toBlockGraph
    IsCycle (nextCell G) (masterRoot m h, ⟨0, by decide⟩) (4 * (blocksOutside m U).length) ∧
    (∀ c : BlockCell (GridBlock m),
      (∃ k, k < 4 * (blocksOutside m U).length ∧
        iter (nextCell G) k (masterRoot m h, ⟨0, by decide⟩) = c) ↔ ¬ U c.1) ∧
    (∀ c : BlockCell (GridBlock m),
      manhattan2D (cellCoords c) (cellCoords (nextCell G c)) = 1) := by
  intro T G
  have hRootMem : masterRoot m h ∈ T.bs := T.root_mem
  obtain ⟨hCyc, hOrb⟩ := T.induces_isCycle (masterRoot m h) hRootMem ⟨0, by decide⟩
  refine ⟨hCyc, ?_, nextCell_manhattan_one (complementGraph_gridLegal h U hConv hCore hOuter)⟩
  intro c
  exact (hOrb c).trans (mem_blocksOutside_iff U c.1)

/--
**Full Grid Spanning Cycle (`master_spanning_cycle`)**:
Specializing `U = ∅`, `T_master` induces a single Hamiltonian `IsCycle` of exact length
`4 * (m * m)` visiting all `4 * m²` cells of `Fin m × Fin m` with Manhattan-1 steps.
-/
theorem master_spanning_cycle {m margin : Nat} (h : ValidMasterParams m margin) :
    ∃ G : BlockGraph (GridBlock m),
      IsCycle (nextCell G) (masterRoot m h, ⟨0, by decide⟩) (4 * (m * m)) ∧
      (∀ c : BlockCell (GridBlock m),
        ∃ k, k < 4 * (m * m) ∧ iter (nextCell G) k (masterRoot m h, ⟨0, by decide⟩) = c) ∧
      (∀ c : BlockCell (GridBlock m),
        manhattan2D (cellCoords c) (cellCoords (nextCell G c)) = 1) := by
  let UEmpty : BlockSet (GridBlock m) := fun _ => False
  haveI : DecidablePred UEmpty := fun _ => isFalse id
  have hConv : (masterRibTree m margin h).RibConvex UEmpty := fun _ _ hF => False.elim hF
  have hCore : (masterRibTree m margin h).CoreConsistent UEmpty := fun _ _ _ hF => False.elim hF
  have hOuter : Disjoint UEmpty (Gamma_outer m) := fun _ hF => False.elim hF
  obtain ⟨hCyc, hOrb, hMan⟩ := master_complement_cycle h UEmpty hConv hCore hOuter
  have hFilterAll : blocksOutside m UEmpty = allGridBlocks m := by
    unfold blocksOutside UEmpty
    have hall : ∀ (xs : List (GridBlock m)),
        xs.filter (fun _ => !decide False) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih => simp [List.filter, ih]
    exact hall (allGridBlocks m)
  rw [hFilterAll, allGridBlocks_length] at hCyc hOrb
  exact ⟨_, hCyc, fun c => (hOrb c).mpr id, hMan⟩

/-! ### Internal Tree Structure of `T_core` (for Core-Bridge Grafting in `Rescue.lean`) -/

/-- Duplicate-free list of blocks in `T_core m margin`. -/
def coreBlocksList (m margin : Nat) : List (GridBlock m) :=
  (allGridBlocks m).filter (fun b => decide (T_core m margin b))

theorem mem_coreBlocksList_iff (m margin : Nat) (b : GridBlock m) :
    b ∈ coreBlocksList m margin ↔ T_core m margin b := by
  unfold coreBlocksList
  simp [mem_allGridBlocks]

theorem nodup_coreBlocksList (m margin : Nat) : ListNodup (coreBlocksList m margin) :=
  nodup_filter _ (nodup_allGridBlocks m)

/-- Internal parent map on `T_core` rooted at `coreBridgeInner = (y₀, c_spine)`. -/
def coreInternalParent (m margin : Nat) (h : ValidMasterParams m margin)
    (b : GridBlock m) : Option (GridBlock m × Quad) :=
  if b = coreBridgeInner m margin h then
    none
  else if T_core m margin b then
    masterRibParentDir m margin h b
  else
    none

/-- Internal tree depth on `T_core` (`0` at `(y₀, c_spine)`). -/
def coreInternalDepth (m margin : Nat) (b : GridBlock m) : Nat :=
  (b.2.val - cSpine margin) + natDist b.1.val (yMid m)

/-- `T_core` forms a `ParentTreeSpec` rooted at `coreBridgeInner = (y₀, c_spine)`. -/
def coreParentTreeSpec (m margin : Nat) (h : ValidMasterParams m margin) :
    ParentTreeSpec (GridBlock m) where
  bs       := coreBlocksList m margin
  nodup    := nodup_coreBlocksList m margin
  root     := coreBridgeInner m margin h
  root_mem := (mem_coreBlocksList_iff m margin _).mpr (coreBridgeInner_in_core h)
  par      := coreInternalParent m margin h
  depth    := coreInternalDepth m margin
  root_par := by unfold coreInternalParent; simp
  root_depth := by
    unfold coreInternalDepth coreBridgeInner natDist
    simp
  non_root_par := fun b hb hbr => by
    have hbCore : T_core m margin b := (mem_coreBlocksList_iff m margin b).mp hb
    have hbNotOut : ¬ Gamma_outer m b := core_disjoint_outer h b hbCore
    obtain ⟨p₀, hp₀⟩ := (masterRibTree m margin h).non_outer_has_parent b hbNotOut
    change (masterRibParentDir m margin h b).map Prod.fst = some p₀ at hp₀
    cases hp : masterRibParentDir m margin h b with
    | none => rw [hp] at hp₀; nomatch hp₀
    | some pq =>
      rcases pq with ⟨p, q⟩
      have hRibPar : (masterRibTree m margin h).parent b = some p := by
        show (masterRibParentDir m margin h b).map Prod.fst = some p
        rw [hp]; rfl
      have hpCore : T_core m margin p := by
        cases Classical.em (T_core m margin p) with
        | inl hYes => exact hYes
        | inr hNo =>
          have ⟨hbe, _⟩ := (master_unique_bridge_edge h b p hbCore hRibPar).mp hNo
          exact False.elim (hbr hbe)
      have hpNotOut : ¬ Gamma_outer m p := core_disjoint_outer h p hpCore
      have ⟨_, hDepthLt⟩ := masterRibParentDir_step_and_depth h hp
      unfold masterRibDepth at hDepthLt
      simp only [hpNotOut, hpCore, hbNotOut, hbCore, ↓reduceIte] at hDepthLt
      refine ⟨p, q, ?_, (mem_coreBlocksList_iff m margin p).mpr hpCore, ?_⟩
      · unfold coreInternalParent
        rw [if_neg hbr, if_pos hbCore]
        exact hp
      · unfold coreInternalDepth
        omega
  wall_unique := fun b₁ _ b₂ _ p q h₁ h₂ => by
    unfold coreInternalParent at h₁ h₂
    if hb₁ : b₁ = coreBridgeInner m margin h then simp [hb₁] at h₁
    else if hc₁ : T_core m margin b₁ then
      rw [if_neg hb₁, if_pos hc₁] at h₁
      if hb₂ : b₂ = coreBridgeInner m margin h then simp [hb₂] at h₂
      else if hc₂ : T_core m margin b₂ then
        rw [if_neg hb₂, if_pos hc₂] at h₂
        exact isGridStep_unique
          (masterRibParentDir_step_and_depth h h₁).1
          (masterRibParentDir_step_and_depth h h₂).1
      else simp [hb₂, hc₂] at h₂
    else simp [hb₁, hc₁] at h₁
  wall_avail := fun b _ c _ p q hb hc => by
    unfold coreInternalParent at hb hc
    if hbr : b = coreBridgeInner m margin h then simp [hbr] at hb
    else if hbc : T_core m margin b then
      rw [if_neg hbr, if_pos hbc] at hb
      if hcr : c = coreBridgeInner m margin h then simp [hcr] at hc
      else if hcc : T_core m margin c then
        rw [if_neg hcr, if_pos hcc] at hc
        have ⟨hStepPB, hLtPB⟩ := masterRibParentDir_step_and_depth h hb
        have ⟨hStepBC, hLtBC⟩ := masterRibParentDir_step_and_depth h hc
        have hcp : c = p := isGridStep_unique hStepBC (isGridStep_symm hStepPB)
        subst hcp
        omega
      else simp [hcr, hcc] at hc
    else simp [hbr, hbc] at hb

end SnakeProof
