import SnakeProof.Basic
import SnakeProof.TreeCycle
import SnakeProof.GridMaster

/-!
# SnakeProof.Rescue

Pure-Lean 4 (zero Mathlib) formalization of the **Pass-1 Rescue Theorem** (Theorem 3.4)
and mixed-schedule flush evacuation:

1. **Monotone Cyclic Snake Safety (`MonotoneOnCycle`)**:
   - Any snake `body` whose cells lie in strict forward cyclic order along a `SimpleCycle C`
     is self-collision-free (`NoDup body`) with `body.length ≤ C.cells.length`.
   - **`MonotoneOnCycle.step_safe` & `full_length_steps_into_tail`**:
     Stepping to the next cell along `C` NEVER collides with the non-vacating body
     `body.take (body.length - 1)` — **including at maximum occupancy `body.length = |C|`**,
     where `newHead` is the exact vacating tail cell `body[body.length - 1]`!
   - **`MonotoneOnCycle.eat_safe` & `mixed_schedule_safe`**:
     Both non-eating steps (`stepSnake`) and free-cell eating steps (`eatSnake`), as well
     as any arbitrary multi-step mixed eating/non-eating schedule (`advanceCycleMixed`),
     preserve `MonotoneOnCycle C` and `NoDup` forever with zero self-collisions.

2. **Multi-Raid Grafting (`ValidRaidChain`, `rescueGraph`, `rescue_chain_isCycle`)**:
   - If pairwise-disjoint raid trees `S₁, ..., S_k` each attach by a single bridge edge
     to a base tree `T_base` (such as `T_master \ U`), inductively splicing them produces
     a single simple cycle of exact length `|C(T_base)| + 4 * ∑ |S_i|` visiting the exact
     cells of `T_base ∪ ⋃ S_i`.

3. **Concrete Pass-1 Rescue Theorem on `GridBlock m` (`pass1_rescue_theorem`, `rescue_graft_core_bridge`)**:
   - Instantiates `T_rescue = (T_master \ U) ∪ ⋃_{i=1}^k S_i` on `Fin m × Fin m`, proving
     `T_rescue` spans `V \ T_core` with a single `SimpleCycle` of exact length
     `4 * |V \ T_core| = 4 * (m² - |T_core|)` (Manhattan-1 steps on the `2m × 2m` cell grid),
     zero self-collisions for any monotone-ordered snake (even at `len = |C(T_rescue)|`),
     and exact grafting of `T_core` across `e_bridge` to full length `4 * m²`!
-/

namespace SnakeProof

/-! ## Section 1: Monotone Cyclic Snake Safety Along Any `SimpleCycle` -/

private theorem add_mod_inj {s a b L : Nat}
    (ha : a < L) (hb : b < L) (hmod : (s + a) % L = (s + b) % L) : a = b := by
  have h1 : L * ((s + a) / L) + (s + a) % L = s + a := Nat.div_add_mod (s + a) L
  have h2 : L * ((s + b) / L) + (s + b) % L = s + b := Nat.div_add_mod (s + b) L
  have hq : (s + a) / L = (s + b) / L := by
    if hlt : (s + a) / L < (s + b) / L then
      have hmul : L * ((s + a) / L + 1) ≤ L * ((s + b) / L) := Nat.mul_le_mul_left L hlt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    else if hgt : (s + b) / L < (s + a) / L then
      have hmul : L * ((s + b) / L + 1) ≤ L * ((s + a) / L) := Nat.mul_le_mul_left L hgt
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    else
      omega
  rw [hq, hmod] at h1
  have hsum : s + a = s + b := h1.symm.trans h2
  omega

theorem SimpleCycle.cellAt_add_length {Cell : Type} (C : SimpleCycle Cell) (n : Nat) :
    C.cellAt (n + C.cells.length) = C.cellAt n := by
  unfold SimpleCycle.cellAt
  simp [Nat.add_mod_right]

theorem SimpleCycle.cellAt_succ_of_eq {Cell : Type} (C : SimpleCycle Cell)
    {a b : Nat} (h : C.cellAt a = C.cellAt b) :
    C.cellAt (a + 1) = C.cellAt (b + 1) := by
  have hmod : a % C.cells.length = b % C.cells.length :=
    C.nodup (a % C.cells.length) (b % C.cells.length)
      (Nat.mod_lt a C.nonempty) (Nat.mod_lt b C.nonempty) h
  unfold SimpleCycle.cellAt
  have hmod1 : (a + 1) % C.cells.length = (b + 1) % C.cells.length := by
    rw [Nat.add_mod a 1, Nat.add_mod b 1, hmod]
  simp only [hmod1]

private theorem list_lt_length_of_lt_take {α : Type} :
    ∀ (xs : List α) (n i : Nat), i < (xs.take n).length → i < xs.length
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, hi => by simp at hi
  | _ :: _, _ + 1, 0, _ => Nat.zero_lt_succ _
  | _ :: xs, n + 1, i + 1, hi =>
    Nat.succ_lt_succ (list_lt_length_of_lt_take xs n i (Nat.lt_of_succ_lt_succ hi))

private theorem list_getElem_take {α : Type} :
    ∀ (xs : List α) (n i : Nat) (hi : i < (xs.take n).length),
      (xs.take n)[i]'hi = xs[i]'(list_lt_length_of_lt_take xs n i hi)
  | [], _, _, hi => by simp at hi
  | _ :: _, 0, _, hi => by simp at hi
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: xs, n + 1, i + 1, hi =>
    list_getElem_take xs n i (Nat.lt_of_succ_lt_succ hi)

private theorem stepSnake_getElem_zero {Cell : Type} (newHead : Cell) :
    ∀ (body : List Cell) (h : 0 < (stepSnake newHead body).length),
      (stepSnake newHead body)[0]'h = newHead
  | [], h => by simp [stepSnake] at h
  | _ :: _, _ => rfl

private theorem stepSnake_getElem_succ {Cell : Type} (newHead : Cell) :
    ∀ (body : List Cell) (j : Nat) (hj : j + 1 < (stepSnake newHead body).length),
      (stepSnake newHead body)[j + 1]'hj =
        body[j]'(by rw [stepSnake_length] at hj; omega)
  | [], _, hj => by simp [stepSnake] at hj
  | x :: xs, j, hj =>
    list_getElem_take (newHead :: x :: xs) (xs.length + 1) (j + 1) hj

private theorem getElem_zero_congr {α : Type} {xs ys : List α}
    (heq : xs = ys) (hx : 0 < xs.length) (hy : 0 < ys.length) :
    xs[0]'hx = ys[0]'hy := by
  subst heq
  rfl

private theorem list_mem_iff_getElem {α : Type} :
    ∀ (xs : List α) (x : α), x ∈ xs ↔ ∃ (i : Nat) (hi : i < xs.length), xs[i]'hi = x
  | [], _ => by simp
  | a :: as, x => by
    simp only [List.mem_cons]
    rw [list_mem_iff_getElem as x]
    constructor
    · intro h
      cases h with
      | inl hxa => exact ⟨0, Nat.zero_lt_succ _, hxa.symm⟩
      | inr hrest =>
        rcases hrest with ⟨i, hi, heq⟩
        exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
    · rintro ⟨i, hi, heq⟩
      cases i with
      | zero => exact Or.inl heq.symm
      | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, heq⟩

private theorem strict_mono_ge_id {pos : Nat → Nat} {n : Nat}
    (hmono : ∀ i j, i < j → j < n → pos i < pos j) :
    ∀ k, k < n → k ≤ pos k
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    have ih := strict_mono_ge_id hmono k (Nat.lt_of_succ_lt hk)
    have hlt := hmono k (k + 1) (Nat.lt_succ_self k) hk
    omega

private theorem strict_mono_eq_id_of_lt {pos : Nat → Nat} {L : Nat}
    (hpos : 0 < L)
    (hmono : ∀ i j, i < j → j < L → pos i < pos j)
    (htop : pos (L - 1) < L) :
    ∀ k, k < L → pos k = k := by
  have hupper : ∀ m, m < L → pos (L - 1 - m) ≤ L - 1 - m := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : L - 1 - 0 = L - 1 := by omega
      rw [h0]
      omega
    | succ m ihm =>
      intro hm
      have prev := ihm (Nat.lt_of_succ_lt hm)
      have hlt := hmono (L - 1 - (m + 1)) (L - 1 - m) (by omega) (by omega)
      omega
  intro k hk
  have hge := strict_mono_ge_id hmono k hk
  have hle := hupper (L - 1 - k) (by omega)
  have hsub : L - 1 - (L - 1 - k) = k := by omega
  rw [hsub] at hle
  omega

/--
`MonotoneOnCycle C body` states that `body` (head at index `0`, tail at index
`body.length - 1`) is non-empty and lies in strict forward cyclic order along `C`:
there exist a cyclic anchor `base` and strictly increasing offsets
`0 ≤ pos 0 < pos 1 < ... < pos (len - 1) < C.cells.length` such that
`body[i] = C.cellAt (base + pos (len - 1 - i))` for all `i < len`.
-/
structure MonotoneOnCycle {Cell : Type} (C : SimpleCycle Cell) (body : List Cell) : Prop where
  nonempty : 0 < body.length
  witness  : ∃ (base : Nat) (pos : Nat → Nat),
    (∀ i j, i < j → j < body.length → pos i < pos j) ∧
    pos (body.length - 1) < C.cells.length ∧
    (∀ (i : Nat) (hi : i < body.length),
      body[i]'hi = C.cellAt (base + pos (body.length - 1 - i)))

/-- One eating snake step: push `newHead` at the front without dropping the tail. -/
def eatSnake {Cell : Type} (newHead : Cell) (body : List Cell) : List Cell :=
  newHead :: body

/--
Mixed eating / non-eating trajectory along `C`: at step `k`, if `appleAt k = true` AND
the next cell `C.cellAt (h_idx + 1 + k)` is unoccupied (valid free-cell apple), eat it;
otherwise execute a standard non-eating step (`stepSnake`).
-/
def advanceCycleMixed {Cell : Type} [DecidableEq Cell]
    (C : SimpleCycle Cell) (h_idx : Nat) (appleAt : Nat → Bool) :
    Nat → List Cell → List Cell
  | 0,     body => body
  | k + 1, body =>
    let cur := advanceCycleMixed C h_idx appleAt k body
    let nextH := C.cellAt (h_idx + 1 + k)
    if appleAt k && !decide (nextH ∈ cur) then
      eatSnake nextH cur
    else
      stepSnake nextH cur

namespace MonotoneOnCycle

/-- Any snake in monotone cyclic order on `C` has length at most `|C|`. -/
theorem length_le {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) : body.length ≤ C.cells.length := by
  obtain ⟨_, pos, hmono, htop, _⟩ := hMono.witness
  have hge := strict_mono_ge_id hmono (body.length - 1) (Nat.sub_lt hMono.nonempty (by decide))
  omega

/-- Any snake in monotone cyclic order on `C` has pairwise-distinct cells (`NoDup`). -/
theorem nodup {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) : NoDup body := by
  obtain ⟨base, pos, hmono, htop, hbody⟩ := hMono.witness
  intro i j hi hj heq
  rw [hbody i hi, hbody j hj] at heq
  have ha_lt : pos (body.length - 1 - i) < C.cells.length := by
    if hi0 : i = 0 then
      have h0 : body.length - 1 - i = body.length - 1 := by omega
      rw [h0]; exact htop
    else
      exact Nat.lt_trans (hmono _ _ (by omega) (by omega)) htop
  have hb_lt : pos (body.length - 1 - j) < C.cells.length := by
    if hj0 : j = 0 then
      have h0 : body.length - 1 - j = body.length - 1 := by omega
      rw [h0]; exact htop
    else
      exact Nat.lt_trans (hmono _ _ (by omega) (by omega)) htop
  have hmod : (base + pos (body.length - 1 - i)) % C.cells.length =
              (base + pos (body.length - 1 - j)) % C.cells.length :=
    C.nodup _ _ (Nat.mod_lt _ C.nonempty) (Nat.mod_lt _ C.nonempty) heq
  have hpos_eq : pos (body.length - 1 - i) = pos (body.length - 1 - j) :=
    add_mod_inj ha_lt hb_lt hmod
  if hij : i < j then
    have hlt := hmono (body.length - 1 - j) (body.length - 1 - i) (by omega) (by omega)
    omega
  else if hji : j < i then
    have hlt := hmono (body.length - 1 - i) (body.length - 1 - j) (by omega) (by omega)
    omega
  else
    omega

/-- Every cell of a `MonotoneOnCycle C body` snake belongs to `C.cells`. -/
theorem all_in_cycle {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) : ∀ c, c ∈ body → c ∈ C.cells := by
  obtain ⟨base, pos, _, _, hbody⟩ := hMono.witness
  intro c hc
  obtain ⟨i, hi, rfl⟩ := (list_mem_iff_getElem body c).mp hc
  rw [hbody i hi]
  exact C.cellAt_mem _

/--
**Core Non-Eating Step Safety Theorem (`MonotoneOnCycle.step_safe`)**:
If `body` lies in monotone cyclic order along `C` with head `body[0] = C.cellAt h_idx`,
then stepping to `newHead = C.cellAt (h_idx + 1)`:
1. **Never collides with the non-vacating body** `body.take (body.length - 1)`
   (even when `body.length = C.cells.length`!),
2. Preserves `MonotoneOnCycle C (stepSnake newHead body)` and `NoDup`,
3. Places `newHead` at index `0` of `stepSnake newHead body`.
-/
theorem step_safe {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) {h_idx : Nat}
    (hHead : body[0]'hMono.nonempty = C.cellAt h_idx) :
    let newHead := C.cellAt (h_idx + 1)
    newHead ∉ body.take (body.length - 1) ∧
    MonotoneOnCycle C (stepSnake newHead body) ∧
    NoDup (stepSnake newHead body) ∧
    (stepSnake newHead body)[0]'(by rw [stepSnake_length]; exact hMono.nonempty) = newHead := by
  intro newHead
  obtain ⟨base, pos, hmono, htop, hbody⟩ := hMono.witness
  have hHead0 : body[0]'hMono.nonempty = C.cellAt (base + pos (body.length - 1)) := by
    have h0 := hbody 0 hMono.nonempty
    have hsub : body.length - 1 - 0 = body.length - 1 := by omega
    rw [hsub] at h0
    exact h0
  have hNewHeadEq : newHead = C.cellAt (base + pos (body.length - 1) + 1) :=
    SimpleCycle.cellAt_succ_of_eq C (hHead.symm.trans hHead0)
  -- 1. Collision-freedom against `body.take (body.length - 1)`
  have hAvoid : newHead ∉ body.take (body.length - 1) := by
    intro hMem
    obtain ⟨i, hi_take, heq⟩ := (list_mem_iff_getElem _ newHead).mp hMem
    have htake_len : (body.take (body.length - 1)).length = body.length - 1 := by
      have hlen : ∀ (n : Nat) (xs : List Cell), n ≤ xs.length → (xs.take n).length = n := by
        intro n; induction n with
        | zero => intros; rfl
        | succ m ihm =>
          intro xs hle; cases xs with
          | nil => simp at hle
          | cons _ as =>
            show (as.take m).length + 1 = m + 1
            rw [ihm as (Nat.le_of_succ_le_succ hle)]
      exact hlen (body.length - 1) body (by omega)
    have hi_lt : i < body.length - 1 := by omega
    have hi_body : i < body.length := by omega
    rw [list_getElem_take body (body.length - 1) i hi_take, hbody i hi_body, hNewHeadEq] at heq
    let m := body.length - 1 - i
    have hm_ge1 : 1 ≤ m := by omega
    have hm_lt : m < body.length := by omega
    have hpos_ge1 : 1 ≤ pos m := by
      have h01 := hmono 0 m (by omega) hm_lt
      omega
    have hpos_le : pos m ≤ pos (body.length - 1) := by
      if hm_top : m = body.length - 1 then
        rw [hm_top]; exact Nat.le_refl _
      else
        exact Nat.le_of_lt (hmono m (body.length - 1) (by omega) (by omega))
    have hmod : ((base + 1) + (pos m - 1)) % C.cells.length =
                ((base + 1) + pos (body.length - 1)) % C.cells.length := by
      have hl : (base + 1) + (pos m - 1) = base + pos m := by omega
      have hr : (base + 1) + pos (body.length - 1) = base + pos (body.length - 1) + 1 := by omega
      rw [hl, hr]
      exact C.nodup _ _ (Nat.mod_lt _ C.nonempty) (Nat.mod_lt _ C.nonempty) heq
    have hinj := add_mod_inj (by omega) htop hmod
    omega
  -- 2. New head at index `0`
  have hNextHead0 :
      (stepSnake newHead body)[0]'(by rw [stepSnake_length]; exact hMono.nonempty) = newHead :=
    stepSnake_getElem_zero newHead body _
  -- 3. `MonotoneOnCycle C (stepSnake newHead body)`
  have hNextMono : MonotoneOnCycle C (stepSnake newHead body) := by
    refine { nonempty := by rw [stepSnake_length]; exact hMono.nonempty, witness := ?_ }
    if hlen1 : body.length = 1 then
      refine ⟨base + pos 0 + 1, fun _ => 0, ?_, C.nonempty, ?_⟩
      · intro i j hij hj
        rw [stepSnake_length, hlen1] at hj
        omega
      · intro i hi
        rw [stepSnake_length, hlen1] at hi
        have hi0 : i = 0 := by omega
        subst hi0
        rw [hNextHead0, hNewHeadEq, hlen1]
        rfl
    else
      have hlen_ge2 : 2 ≤ body.length := by have := hMono.nonempty; omega
      have hpos1_ge1 : 1 ≤ pos 1 := by
        have h01 := hmono 0 1 (by decide) hlen_ge2
        omega
      let base' := base + pos 1
      let pos' : Nat → Nat := fun k =>
        if k < body.length - 1 then pos (k + 1) - pos 1
        else pos (body.length - 1) + 1 - pos 1
      refine ⟨base', pos', ?_, ?_, ?_⟩
      · intro i j hij hj
        rw [stepSnake_length] at hj
        dsimp only [pos']
        if hj_lt : j < body.length - 1 then
          have hi_lt : i < body.length - 1 := by omega
          rw [if_pos hi_lt, if_pos hj_lt]
          have hij' := hmono (i + 1) (j + 1) (by omega) (by omega)
          have h01 : pos 1 ≤ pos (i + 1) := by
            if hi0 : i = 0 then subst hi0; exact Nat.le_refl _
            else exact Nat.le_of_lt (hmono 1 (i + 1) (by omega) (by omega))
          omega
        else
          have hj_eq : j = body.length - 1 := by omega
          have hi_lt : i < body.length - 1 := by omega
          rw [if_pos hi_lt, if_neg hj_lt]
          have h01 : pos 1 ≤ pos (i + 1) := by
            if hi0 : i = 0 then subst hi0; exact Nat.le_refl _
            else exact Nat.le_of_lt (hmono 1 (i + 1) (by omega) (by omega))
          have hitop : pos (i + 1) ≤ pos (body.length - 1) := by
            if hit : i + 1 = body.length - 1 then rw [hit]; exact Nat.le_refl _
            else exact Nat.le_of_lt (hmono (i + 1) (body.length - 1) (by omega) (by omega))
          omega
      · rw [stepSnake_length]
        dsimp only [pos']
        rw [if_neg (Nat.lt_irrefl _)]
        omega
      · intro i hi
        have hi_b : i < body.length := by rw [stepSnake_length] at hi; exact hi
        cases i with
        | zero =>
          rw [hNextHead0, hNewHeadEq]
          rw [stepSnake_length]
          have hsub : body.length - 1 - 0 = body.length - 1 := by omega
          rw [hsub]
          dsimp only [base', pos']
          rw [if_neg (Nat.lt_irrefl _)]
          have hle1 : pos 1 ≤ pos (body.length - 1) + 1 := by
            if hb2 : body.length = 2 then
              have h2 : body.length - 1 = 1 := by omega
              rw [h2]; omega
            else
              have hlt := hmono 1 (body.length - 1) (by omega) (by omega)
              omega
          have hsum : base + pos 1 + (pos (body.length - 1) + 1 - pos 1) =
                      base + pos (body.length - 1) + 1 := by omega
          rw [hsum]
        | succ j =>
          rw [stepSnake_getElem_succ newHead body j hi, hbody j (by omega)]
          rw [stepSnake_length]
          have hk_lt : body.length - 1 - (j + 1) < body.length - 1 := by omega
          dsimp only [base', pos']
          rw [if_pos hk_lt]
          have hk1 : body.length - 1 - (j + 1) + 1 = body.length - 1 - j := by omega
          rw [hk1]
          have hge_p1 : pos 1 ≤ pos (body.length - 1 - j) := by
            if heq1 : body.length - 1 - j = 1 then
              rw [heq1]; exact Nat.le_refl _
            else
              exact Nat.le_of_lt (hmono 1 (body.length - 1 - j) (by omega) (by omega))
          have hsum : base + pos 1 + (pos (body.length - 1 - j) - pos 1) =
                      base + pos (body.length - 1 - j) := by omega
          rw [hsum]
  exact ⟨hAvoid, hNextMono, hNextMono.nodup, hNextHead0⟩

/--
**Full-Cycle Tail-Vacating Theorem (`MonotoneOnCycle.full_length_steps_into_tail`)**:
At maximum cycle occupancy `body.length = C.cells.length`, the next cell along `C` is
the EXACT vacating tail cell `body[body.length - 1]` and never collides with the
remaining `body.length - 1` body cells!
-/
theorem full_length_steps_into_tail {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) (hFull : body.length = C.cells.length)
    {h_idx : Nat} (hHead : body[0]'hMono.nonempty = C.cellAt h_idx) :
    let newHead := C.cellAt (h_idx + 1)
    newHead = body[body.length - 1]'(Nat.sub_lt hMono.nonempty (by decide)) ∧
    newHead ∉ body.take (body.length - 1) ∧
    NoDup (stepSnake newHead body) := by
  intro newHead
  obtain ⟨hAvoid, _, hNodupNext, _⟩ := hMono.step_safe hHead
  obtain ⟨base, pos, hmono, htop, hbody⟩ := hMono.witness
  have hId : ∀ k, k < C.cells.length → pos k = k :=
    strict_mono_eq_id_of_lt C.nonempty (by rw [← hFull]; exact hmono) (by rw [hFull] at htop; exact htop)
  have hHead0 : body[0]'hMono.nonempty = C.cellAt (base + (C.cells.length - 1)) := by
    have h0 := hbody 0 hMono.nonempty
    have hsub : body.length - 1 - 0 = C.cells.length - 1 := by omega
    rw [hsub, hId (C.cells.length - 1) (Nat.sub_lt C.nonempty (by decide))] at h0
    exact h0
  have hTail : body[body.length - 1]'(Nat.sub_lt hMono.nonempty (by decide)) = C.cellAt base := by
    have ht := hbody (body.length - 1) (Nat.sub_lt hMono.nonempty (by decide))
    have hsub : body.length - 1 - (body.length - 1) = 0 := by omega
    rw [hsub, hId 0 C.nonempty, Nat.add_zero] at ht
    exact ht
  have hNew : newHead = C.cellAt base := by
    have h1 := SimpleCycle.cellAt_succ_of_eq C (hHead.symm.trans hHead0)
    have hsum : base + (C.cells.length - 1) + 1 = base + C.cells.length := by
      have := C.nonempty; omega
    rw [hsum, C.cellAt_add_length] at h1
    exact h1
  exact ⟨hNew.trans hTail.symm, hAvoid, hNodupNext⟩

/--
**Multi-Step Non-Eating Trajectory Safety (`MonotoneOnCycle.advance_safe`)**:
Advancing `body` for ANY `t` non-eating steps along `C` preserves `MonotoneOnCycle C`
and `NoDup`, with zero self-collisions on every step!
-/
theorem advance_safe {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) {h_idx : Nat}
    (hHead : body[0]'hMono.nonempty = C.cellAt h_idx) :
    ∀ t : Nat,
      let cur := advanceSnake (fun k => C.cellAt (h_idx + 1 + k)) t body
      MonotoneOnCycle C cur ∧
      NoDup cur ∧
      cur[0]'(by rw [advanceSnake_length]; exact hMono.nonempty) = C.cellAt (h_idx + t) ∧
      C.cellAt (h_idx + 1 + t) ∉ cur.take (cur.length - 1) := by
  intro t
  induction t with
  | zero =>
    dsimp only [advanceSnake]
    obtain ⟨hAvoid, _, _, _⟩ := hMono.step_safe hHead
    have h0 : h_idx + 0 = h_idx := Nat.add_zero h_idx
    have h1 : h_idx + 1 + 0 = h_idx + 1 := Nat.add_zero (h_idx + 1)
    simp only [h0, h1]
    exact ⟨hMono, hMono.nodup, hHead, hAvoid⟩
  | succ k ih =>
    rcases ih with ⟨hMonoK, _, hHeadK, _⟩
    have hIdxEq : h_idx + 1 + k = (h_idx + k) + 1 := by omega
    obtain ⟨_, hMonoNext, hNodupNext, hHeadNext⟩ := hMonoK.step_safe hHeadK
    let cur1 := advanceSnake (fun j => C.cellAt (h_idx + 1 + j)) (k + 1) body
    have hCur1Eq : cur1 = stepSnake (C.cellAt ((h_idx + k) + 1))
        (advanceSnake (fun j => C.cellAt (h_idx + 1 + j)) k body) := by
      dsimp only [cur1, advanceSnake]
      rw [hIdxEq]
    have hMonoCur1 : MonotoneOnCycle C cur1 := hCur1Eq ▸ hMonoNext
    have hNodupCur1 : NoDup cur1 := hCur1Eq ▸ hNodupNext
    have hHeadCur1 : cur1[0]'(by rw [advanceSnake_length]; exact hMono.nonempty) =
        C.cellAt (h_idx + (k + 1)) := by
      have h0 := (getElem_zero_congr hCur1Eq
        (by rw [advanceSnake_length]; exact hMono.nonempty)
        (by rw [stepSnake_length]; exact hMonoK.nonempty)).trans hHeadNext
      have h1 : (h_idx + k) + 1 = h_idx + (k + 1) := by omega
      rw [h1] at h0
      exact h0
    obtain ⟨hAvoidCur1, _, _, _⟩ := hMonoCur1.step_safe hHeadCur1
    have hIdx2 : (h_idx + (k + 1)) + 1 = h_idx + 1 + (k + 1) := by omega
    rw [hIdx2] at hAvoidCur1
    exact ⟨hMonoCur1, hNodupCur1, hHeadCur1, hAvoidCur1⟩

/--
**Eating Step Safety (`MonotoneOnCycle.eat_safe`)**:
If `newHead = C.cellAt (h_idx + 1)` is unoccupied (`newHead ∉ body`, e.g. holds an apple),
eating `newHead` forces `body.length < |C|` and preserves `MonotoneOnCycle C` and `NoDup`!
-/
theorem eat_safe {Cell : Type} {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) {h_idx : Nat}
    (hHead : body[0]'hMono.nonempty = C.cellAt h_idx)
    (hFree : C.cellAt (h_idx + 1) ∉ body) :
    let newHead := C.cellAt (h_idx + 1)
    body.length < C.cells.length ∧
    MonotoneOnCycle C (eatSnake newHead body) ∧
    NoDup (eatSnake newHead body) ∧
    (eatSnake newHead body)[0]'(Nat.zero_lt_succ _) = newHead := by
  intro newHead
  have hLe : body.length ≤ C.cells.length := hMono.length_le
  have hLt : body.length < C.cells.length := by
    if hEq : body.length = C.cells.length then
      obtain ⟨hEqTail, _, _⟩ := hMono.full_length_steps_into_tail hEq hHead
      have hTailMem : body[body.length - 1]'(Nat.sub_lt hMono.nonempty (by decide)) ∈ body :=
        (list_mem_iff_getElem body _).mpr ⟨body.length - 1, Nat.sub_lt hMono.nonempty (by decide), rfl⟩
      rw [← hEqTail] at hTailMem
      exact False.elim (hFree hTailMem)
    else
      omega
  obtain ⟨base, pos, hmono, htop, hbody⟩ := hMono.witness
  have hHead0 : body[0]'hMono.nonempty = C.cellAt (base + pos (body.length - 1)) := by
    have h0 := hbody 0 hMono.nonempty
    have hsub : body.length - 1 - 0 = body.length - 1 := by omega
    rw [hsub] at h0
    exact h0
  have hNewHeadEq : newHead = C.cellAt (base + pos (body.length - 1) + 1) :=
    SimpleCycle.cellAt_succ_of_eq C (hHead.symm.trans hHead0)
  have hSpanLt : pos (body.length - 1) + 1 - pos 0 < C.cells.length := by
    have hge : pos 0 ≤ pos (body.length - 1) := by
      if h1 : body.length - 1 = 0 then rw [h1]; exact Nat.le_refl _
      else exact Nat.le_of_lt (hmono 0 (body.length - 1) (by omega) (by omega))
    if hWrap : pos (body.length - 1) + 1 - pos 0 = C.cells.length then
      have hWrapSum : base + pos (body.length - 1) + 1 = (base + pos 0) + C.cells.length := by omega
      have hCellEq : newHead = body[body.length - 1]'(Nat.sub_lt hMono.nonempty (by decide)) := by
        rw [hNewHeadEq, hWrapSum, C.cellAt_add_length]
        have ht := hbody (body.length - 1) (Nat.sub_lt hMono.nonempty (by decide))
        have hsub : body.length - 1 - (body.length - 1) = 0 := by omega
        rw [hsub] at ht
        exact ht.symm
      have hMem : newHead ∈ body :=
        (list_mem_iff_getElem body _).mpr
          ⟨body.length - 1, Nat.sub_lt hMono.nonempty (by decide), hCellEq.symm⟩
      exact False.elim (hFree hMem)
    else
      omega
  have hEatMono : MonotoneOnCycle C (eatSnake newHead body) := by
    refine { nonempty := Nat.zero_lt_succ _, witness := ?_ }
    let base' := base + pos 0
    let pos' : Nat → Nat := fun k =>
      if k < body.length then pos k - pos 0 else pos (body.length - 1) + 1 - pos 0
    refine ⟨base', pos', ?_, ?_, ?_⟩
    · intro i j hij hj
      simp only [eatSnake, List.length_cons] at hj
      dsimp only [pos']
      if hj_lt : j < body.length then
        have hi_lt : i < body.length := by omega
        rw [if_pos hi_lt, if_pos hj_lt]
        have h0i : pos 0 ≤ pos i := by
          if hi0 : i = 0 then subst hi0; exact Nat.le_refl _
          else exact Nat.le_of_lt (hmono 0 i (by omega) hi_lt)
        have hij' := hmono i j hij hj_lt
        omega
      else
        have hi_lt : i < body.length := by omega
        rw [if_pos hi_lt, if_neg hj_lt]
        have h0i : pos 0 ≤ pos i := by
          if hi0 : i = 0 then subst hi0; exact Nat.le_refl _
          else exact Nat.le_of_lt (hmono 0 i (by omega) hi_lt)
        have hitop : pos i ≤ pos (body.length - 1) := by
          if hit : i = body.length - 1 then rw [hit]; exact Nat.le_refl _
          else exact Nat.le_of_lt (hmono i (body.length - 1) (by omega) (by omega))
        omega
    · simp only [eatSnake, List.length_cons, Nat.add_sub_cancel]
      dsimp only [pos']
      rw [if_neg (Nat.lt_irrefl _)]
      exact hSpanLt
    · intro i hi
      simp only [eatSnake, List.length_cons] at hi ⊢
      cases i with
      | zero =>
        change newHead = C.cellAt (base' + pos' body.length)
        dsimp only [base', pos']
        rw [if_neg (Nat.lt_irrefl _), hNewHeadEq]
        have h0top : pos 0 ≤ pos (body.length - 1) := by
          if h1 : body.length - 1 = 0 then rw [h1]; exact Nat.le_refl _
          else exact Nat.le_of_lt (hmono 0 (body.length - 1) (by omega) (by omega))
        have hsum : base + pos 0 + (pos (body.length - 1) + 1 - pos 0) =
                    base + pos (body.length - 1) + 1 := by omega
        rw [hsum]
      | succ j =>
        have hj : j < body.length := Nat.lt_of_succ_lt_succ hi
        change body[j]'hj = C.cellAt (base' + pos' (body.length - (j + 1)))
        rw [hbody j hj]
        have hidx : body.length - (j + 1) = body.length - 1 - j := by omega
        rw [hidx]
        dsimp only [base', pos']
        rw [if_pos (by omega)]
        have h0k : pos 0 ≤ pos (body.length - 1 - j) := by
          if hk0 : body.length - 1 - j = 0 then rw [hk0]; exact Nat.le_refl _
          else exact Nat.le_of_lt (hmono 0 (body.length - 1 - j) (by omega) (by omega))
        have hsum : base + pos 0 + (pos (body.length - 1 - j) - pos 0) =
                    base + pos (body.length - 1 - j) := by omega
        rw [hsum]
  exact ⟨hLt, hEatMono, hEatMono.nodup, rfl⟩

/--
**Adversarial Bonus-Apple Schedule Safety (`MonotoneOnCycle.mixed_schedule_safe`)**:
Under ANY sequence of bonus apples `appleAt : Nat → Bool`, following `C` preserves
`MonotoneOnCycle C` and `NoDup` at every step `t : Nat` with zero self-collisions!
-/
theorem mixed_schedule_safe {Cell : Type} [DecidableEq Cell]
    {C : SimpleCycle Cell} {body : List Cell}
    (hMono : MonotoneOnCycle C body) {h_idx : Nat}
    (hHead : body[0]'hMono.nonempty = C.cellAt h_idx)
    (appleAt : Nat → Bool) :
    ∀ t : Nat,
      let cur := advanceCycleMixed C h_idx appleAt t body
      ∃ (hne : 0 < cur.length),
        MonotoneOnCycle C cur ∧
        NoDup cur ∧
        cur[0]'hne = C.cellAt (h_idx + t) := by
  intro t
  induction t with
  | zero =>
    dsimp only [advanceCycleMixed]
    rw [Nat.add_zero]
    exact ⟨hMono.nonempty, hMono, hMono.nodup, hHead⟩
  | succ k ih =>
    rcases ih with ⟨hneK, hMonoK, _, hHeadK⟩
    dsimp only [advanceCycleMixed]
    have hIdx : h_idx + 1 + k = (h_idx + k) + 1 := by omega
    have hIdx' : h_idx + (k + 1) = (h_idx + k) + 1 := by omega
    if hCond : (appleAt k && !decide (C.cellAt (h_idx + 1 + k) ∈ advanceCycleMixed C h_idx appleAt k body)) = true then
      rw [if_pos hCond]
      have hNotMem : C.cellAt ((h_idx + k) + 1) ∉ advanceCycleMixed C h_idx appleAt k body := by
        rw [← hIdx]
        intro hIn
        simp [hIn] at hCond
      obtain ⟨_, hMonoEat, hNodupEat, hHeadEat⟩ := hMonoK.eat_safe hHeadK hNotMem
      rw [← hIdx] at hMonoEat hNodupEat hHeadEat
      refine ⟨Nat.zero_lt_succ _, hMonoEat, hNodupEat, ?_⟩
      rw [hIdx', ← hIdx]
      exact hHeadEat
    else
      rw [if_neg hCond]
      obtain ⟨_, hMonoStep, hNodupStep, hHeadStep⟩ := hMonoK.step_safe hHeadK
      rw [← hIdx] at hMonoStep hNodupStep hHeadStep
      refine ⟨by rw [stepSnake_length]; exact hneK, hMonoStep, hNodupStep, ?_⟩
      rw [hIdx', ← hIdx]
      exact hHeadStep

/-- Count of non-eating steps executed during the first `t` steps of `advanceCycleMixed`. -/
def mixedNonEatingCount {Cell : Type} [DecidableEq Cell]
    (C : SimpleCycle Cell) (h_idx : Nat) (appleAt : Nat → Bool) :
    Nat → List Cell → Nat
  | 0,     _    => 0
  | k + 1, body =>
    let cur := advanceCycleMixed C h_idx appleAt k body
    let nextH := C.cellAt (h_idx + 1 + k)
    if (appleAt k && !decide (nextH ∈ cur)) = true then
      mixedNonEatingCount C h_idx appleAt k body
    else
      mixedNonEatingCount C h_idx appleAt k body + 1

private theorem list_take_self_r {α : Type} : ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | a :: xs => by show a :: xs.take xs.length = a :: xs; rw [list_take_self_r xs]

private theorem list_take_take_le_r {α : Type} :
    ∀ (m n : Nat) (xs : List α), m ≤ n → (xs.take n).take m = xs.take m
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | _ + 1, _ + 1, [], _ => rfl
  | m + 1, n + 1, a :: xs, h => by
    show a :: (xs.take n).take m = a :: xs.take m
    rw [list_take_take_le_r m n xs (Nat.le_of_succ_le_succ h)]

private theorem list_take_append_ge_r {α : Type} :
    ∀ (n : Nat) (xs ys : List α),
      xs.length ≤ n → (xs ++ ys).take n = xs ++ ys.take (n - xs.length)
  | n, [], ys, _ => rfl
  | 0, _ :: _, _, h => by simp at h
  | n + 1, a :: xs, ys, h => by
    show a :: (xs ++ ys).take n = a :: (xs ++ ys.take ((n + 1) - (xs.length + 1)))
    have hsub : (n + 1) - (xs.length + 1) = n - xs.length := by omega
    rw [hsub, list_take_append_ge_r n xs ys (Nat.le_of_succ_le_succ h)]

private theorem list_mem_of_mem_take_r {α : Type} :
    ∀ {n : Nat} {xs : List α} {x : α}, x ∈ xs.take n → x ∈ xs
  | 0, _, _, h => by simp [List.take] at h
  | _ + 1, [], _, h => by simp [List.take] at h
  | n + 1, a :: xs, x, h => by
    simp [List.take] at h
    cases h with
    | inl heq => subst heq; simp
    | inr ht => simp [list_mem_of_mem_take_r ht]

private theorem list_length_take_le_r {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by simp at h
  | n + 1, _ :: xs, h => by
    show (xs.take n).length + 1 = n + 1
    rw [list_length_take_le_r n xs (Nat.le_of_succ_le_succ h)]

/-- Structural decomposition of `advanceCycleMixed`: every cell ahead of the remaining original tail lies in `C.cells`. -/
theorem advanceCycleMixed_decomp {Cell : Type} [DecidableEq Cell]
    (C : SimpleCycle Cell) (h_idx : Nat) (appleAt : Nat → Bool) (body : List Cell) :
    ∀ t : Nat,
      ∃ pref : List Cell,
        (∀ x, x ∈ pref → x ∈ C.cells) ∧
        advanceCycleMixed C h_idx appleAt t body =
          pref ++ body.take (body.length - mixedNonEatingCount C h_idx appleAt t body)
  | 0 => ⟨[], ⟨fun _ h => by simp at h, by
      show body = [] ++ body.take (body.length - 0)
      rw [Nat.sub_zero, List.nil_append, list_take_self_r]⟩⟩
  | k + 1 => by
    obtain ⟨pref, hPref, hEq⟩ := advanceCycleMixed_decomp C h_idx appleAt body k
    dsimp only [advanceCycleMixed, mixedNonEatingCount]
    have hNextMem : C.cellAt (h_idx + 1 + k) ∈ C.cells := C.cellAt_mem (h_idx + 1 + k)
    if hCond : (appleAt k && !decide (C.cellAt (h_idx + 1 + k) ∈ advanceCycleMixed C h_idx appleAt k body)) = true then
      rw [if_pos hCond, if_pos hCond]
      refine ⟨C.cellAt (h_idx + 1 + k) :: pref, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        cases hx with
        | inl h => subst h; exact hNextMem
        | inr h => exact hPref x h
      · unfold eatSnake
        rw [hEq]
        rfl
    else
      rw [if_neg hCond, if_neg hCond]
      unfold stepSnake
      if hrem : mixedNonEatingCount C h_idx appleAt k body < body.length then
        refine ⟨C.cellAt (h_idx + 1 + k) :: pref, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          cases hx with
          | inl h => subst h; exact hNextMem
          | inr h => exact hPref x h
        · have hLenCur : (advanceCycleMixed C h_idx appleAt k body).length =
              pref.length + (body.length - mixedNonEatingCount C h_idx appleAt k body) := by
            rw [hEq, List.length_append,
                list_length_take_le_r (body.length - mixedNonEatingCount C h_idx appleAt k body) body (by omega)]
          rw [hLenCur, hEq]
          show ((C.cellAt (h_idx + 1 + k) :: pref) ++
                  body.take (body.length - mixedNonEatingCount C h_idx appleAt k body)).take
                (pref.length + (body.length - mixedNonEatingCount C h_idx appleAt k body)) =
            (C.cellAt (h_idx + 1 + k) :: pref) ++
              body.take (body.length - (mixedNonEatingCount C h_idx appleAt k body + 1))
          have hGe : (C.cellAt (h_idx + 1 + k) :: pref).length ≤
              pref.length + (body.length - mixedNonEatingCount C h_idx appleAt k body) := by
            simp only [List.length_cons]; omega
          rw [list_take_append_ge_r _ (C.cellAt (h_idx + 1 + k) :: pref)
                (body.take (body.length - mixedNonEatingCount C h_idx appleAt k body)) hGe]
          simp only [List.length_cons]
          have hSub : pref.length + (body.length - mixedNonEatingCount C h_idx appleAt k body) - (pref.length + 1) =
              body.length - (mixedNonEatingCount C h_idx appleAt k body + 1) := by omega
          rw [hSub, list_take_take_le_r
                (body.length - (mixedNonEatingCount C h_idx appleAt k body + 1))
                (body.length - mixedNonEatingCount C h_idx appleAt k body) body (by omega)]
      else
        have hZero1 : body.length - mixedNonEatingCount C h_idx appleAt k body = 0 := by omega
        have hZero2 : body.length - (mixedNonEatingCount C h_idx appleAt k body + 1) = 0 := by omega
        rw [hZero1] at hEq
        rw [List.take_zero, List.append_nil] at hEq
        rw [hZero2, List.take_zero, hEq]
        refine ⟨(C.cellAt (h_idx + 1 + k) :: pref).take pref.length, ?_, (List.append_nil _).symm⟩
        intro x hx
        have hx' := list_mem_of_mem_take_r hx
        simp only [List.mem_cons] at hx'
        cases hx' with
        | inl h => subst h; exact hNextMem
        | inr h => exact hPref x h

/--
**Mixed-Schedule Flush Evacuation (`mixed_flush_all_in_cycle`)**:
Regardless of arbitrary bonus apples eaten along `C`, once at least `body.length`
non-eating steps have occurred during `advanceCycleMixed`, 100% of the snake's cells
lie inside `C.cells` (evacuating every cell outside `C`).
-/
theorem mixed_flush_all_in_cycle {Cell : Type} [DecidableEq Cell]
    (C : SimpleCycle Cell) (h_idx : Nat) (appleAt : Nat → Bool)
    (body : List Cell) (t : Nat)
    (hCount : body.length ≤ mixedNonEatingCount C h_idx appleAt t body) :
    ∀ c, c ∈ advanceCycleMixed C h_idx appleAt t body → c ∈ C.cells := by
  obtain ⟨pref, hPref, hEq⟩ := advanceCycleMixed_decomp C h_idx appleAt body t
  have hZero : body.length - mixedNonEatingCount C h_idx appleAt t body = 0 := by omega
  rw [hZero, List.take_zero, List.append_nil] at hEq
  rw [hEq]
  exact hPref

end MonotoneOnCycle

/-! ## Section 2: Multi-Raid Grafting (`T_rescue = T_base ∪ ⋃_{i=1}^k S_i`) -/

/-- Specification of a single raid tree `S_i` attached by one bridge edge `(launchBlk, bridgeQuad)`. -/
structure RaidSpec (B : Type) [DecidableEq B] where
  blocks     : List B
  graph      : BlockGraph B
  isTree     : InductiveBlockTree blocks graph
  launchBlk  : B
  entryBlk   : B
  bridgeQuad : Quad
  entry_mem  : entryBlk ∈ blocks
  entry_free : graph.link entryBlk (qOpp bridgeQuad) = none

/-- Block-set union `⋃_{R ∈ Rs} R.blocks`. -/
def unionRaidSet {B : Type} [DecidableEq B] : List (RaidSpec B) → BlockSet B
  | []      => fun _ => False
  | R :: Rs => SetUnion (fun b => b ∈ R.blocks) (unionRaidSet Rs)

/-- Total number of 2×2 blocks across all raids `∑_{R ∈ Rs} |R.blocks|`. -/
def totalRaidBlocks {B : Type} [DecidableEq B] : List (RaidSpec B) → Nat
  | []      => 0
  | R :: Rs => R.blocks.length + totalRaidBlocks Rs

/-- Concatenation of all raid block lists. -/
def concatRaidBlocks {B : Type} [DecidableEq B] : List (RaidSpec B) → List B
  | []      => []
  | R :: Rs => R.blocks ++ concatRaidBlocks Rs

theorem concatRaidBlocks_length {B : Type} [DecidableEq B] :
    ∀ Rs : List (RaidSpec B), (concatRaidBlocks Rs).length = totalRaidBlocks Rs
  | []      => rfl
  | R :: Rs => by
    simp only [concatRaidBlocks, totalRaidBlocks, List.length_append]
    rw [concatRaidBlocks_length Rs]

theorem mem_concatRaidBlocks_iff {B : Type} [DecidableEq B] :
    ∀ (Rs : List (RaidSpec B)) (b : B), b ∈ concatRaidBlocks Rs ↔ unionRaidSet Rs b
  | [], _ => by simp [concatRaidBlocks, unionRaidSet]
  | R :: Rs, b => by
    simp only [concatRaidBlocks, unionRaidSet, SetUnion, List.mem_append]
    rw [mem_concatRaidBlocks_iff Rs b]

/--
Inductive witness (`Type`-valued for direct graph construction) that `[R₁, ..., R_k]`
are pairwise block-disjoint raid trees outside `B_base`, each attached to `B_base`
across a distinct unused bridge wall `(launchBlk, bridgeQuad)`.
-/
inductive ValidRaidChain {B : Type} [DecidableEq B]
    (B_base : BlockSet B) (G_base : BlockGraph B) : List (RaidSpec B) → Type where
  | nil : ValidRaidChain B_base G_base []
  | cons {Rs : List (RaidSpec B)}
      (R : RaidSpec B)
      (tail : ValidRaidChain B_base G_base Rs)
      (disj_base : Disjoint B_base (fun w => w ∈ R.blocks))
      (disj_others : Disjoint (unionRaidSet Rs) (fun w => w ∈ R.blocks))
      (launch_in_base : B_base R.launchBlk)
      (launch_free : G_base.link R.launchBlk R.bridgeQuad = none)
      (launch_distinct : ∀ R', R' ∈ Rs →
        ¬ (R'.launchBlk = R.launchBlk ∧ R'.bridgeQuad = R.bridgeQuad)) :
      ValidRaidChain B_base G_base (R :: Rs)

/--
Bundle carrying the constructed `BlockGraph` of `T_base ∪ ⋃_{R ∈ Rs} R` together with
its `ActiveIn` invariant and exact unused-wall characterization on `B_base`.
-/
structure RescueGraphBundle {B : Type} [DecidableEq B]
    (B_base : BlockSet B) (G_base : BlockGraph B) (Rs : List (RaidSpec B)) where
  graph     : BlockGraph B
  active    : ActiveIn graph (SetUnion B_base (unionRaidSet Rs))
  base_free : ∀ u q, B_base u → G_base.link u q = none →
                (∀ R', R' ∈ Rs → ¬ (R'.launchBlk = u ∧ R'.bridgeQuad = q)) →
                graph.link u q = none

/-- Construct the rescue `BlockGraph` inductively across any `ValidRaidChain`. -/
def buildRescueBundle {B : Type} [DecidableEq B]
    {B_base : BlockSet B} {G_base : BlockGraph B}
    (hActBase : ActiveIn G_base B_base) :
    ∀ {Rs : List (RaidSpec B)}, ValidRaidChain B_base G_base Rs →
      RescueGraphBundle B_base G_base Rs
  | [], ValidRaidChain.nil => {
      graph     := G_base
      active    := activeIn_mono hActBase (fun _ hx => Or.inl hx)
      base_free := fun _ _ _ hfree _ => hfree
    }
  | _ :: Rs, ValidRaidChain.cons R tail hDisjBase hDisjOthers hLaunchIn hLaunchFree hDistinct =>
    let prev := buildRescueBundle hActBase tail
    have hDisjPrev : Disjoint (SetUnion B_base (unionRaidSet Rs)) (fun w => w ∈ R.blocks) :=
      disjoint_union hDisjBase hDisjOthers
    have hPrevFree : prev.graph.link R.launchBlk R.bridgeQuad = none :=
      prev.base_free R.launchBlk R.bridgeQuad hLaunchIn hLaunchFree hDistinct
    let G' := spliceRaidGraph prev.graph R.graph
                (SetUnion B_base (unionRaidSet Rs)) R.blocks
                prev.active R.isTree hDisjPrev
                R.launchBlk R.entryBlk R.bridgeQuad
                (Or.inl hLaunchIn) R.entry_mem hPrevFree R.entry_free
    {
      graph := G'
      active := by
        have hAct' := activeIn_spliceRaidGraph prev.graph R.graph
          (SetUnion B_base (unionRaidSet Rs)) R.blocks
          prev.active R.isTree hDisjPrev
          R.launchBlk R.entryBlk R.bridgeQuad
          (Or.inl hLaunchIn) R.entry_mem hPrevFree R.entry_free
        refine activeIn_mono hAct' ?_
        intro x hx
        rcases hx with (hxBase | hxRs) | hxR
        · exact Or.inl hxBase
        · exact Or.inr (Or.inr hxRs)
        · exact Or.inr (Or.inl hxR)
      base_free := fun u q huBase huFree huNotUsed => by
        have hNotCurr : ¬ (u = R.launchBlk ∧ q = R.bridgeQuad) := by
          rintro ⟨hul, hqb⟩
          exact huNotUsed R (List.Mem.head Rs) ⟨hul.symm, hqb.symm⟩
        have hNotEntry : ¬ (u = R.entryBlk ∧ q = qOpp R.bridgeQuad) := by
          rintro ⟨hue, _⟩
          exact hDisjBase u huBase (hue ▸ R.entry_mem)
        have hPrevNone : prev.graph.link u q = none :=
          prev.base_free u q huBase huFree
            (fun R' hR' => huNotUsed R' (List.Mem.tail R hR'))
        have huNotInR : u ∉ R.blocks := hDisjBase u huBase
        have hRNone : R.graph.link u q = none :=
          link_none_of_not_active R.isTree.activeIn huNotInR q
        dsimp only [G', spliceRaidGraph, addEdge, unionBlockGraph]
        rw [if_neg hNotCurr, if_neg hNotEntry]
        simp [hPrevNone, hRNone]
    }

/--
**Multi-Raid Rescue Cycle Theorem (`rescue_chain_isCycle`)**:
Splicing any `ValidRaidChain` of `k` pairwise-disjoint raid trees `S₁, ..., S_k` onto
a Hamiltonian cycle `C_base` of length `L_base` on `(B_base, G_base)` produces a SINGLE
Hamiltonian `IsCycle` of exact length `L_base + 4 * totalRaidBlocks Rs` visiting the
exact cell set `{c : BlockCell B | (B_base ∪ ⋃ S_i) c.1}`!
-/
theorem rescue_chain_isCycle {B : Type} [DecidableEq B]
    {B_base : BlockSet B} {G_base : BlockGraph B}
    (hActBase : ActiveIn G_base B_base)
    {c_root : BlockCell B} {L_base : Nat}
    (hCycBase : IsCycle (nextCell G_base) c_root L_base)
    (hOrbBase : ∀ c : BlockCell B,
      (∃ t, t < L_base ∧ iter (nextCell G_base) t c_root = c) ↔ B_base c.1)
    {Rs : List (RaidSpec B)} (chain : ValidRaidChain B_base G_base Rs) :
    let G_res := (buildRescueBundle hActBase chain).graph
    IsCycle (nextCell G_res) c_root (L_base + 4 * totalRaidBlocks Rs) ∧
    (∀ c : BlockCell B,
      (∃ t, t < L_base + 4 * totalRaidBlocks Rs ∧ iter (nextCell G_res) t c_root = c) ↔
        SetUnion B_base (unionRaidSet Rs) c.1) := by
  dsimp only
  induction chain with
  | nil =>
    dsimp only [buildRescueBundle, totalRaidBlocks, unionRaidSet]
    simp only [Nat.mul_zero, Nat.add_zero]
    refine ⟨hCycBase, fun c => ?_⟩
    rw [hOrbBase c]
    exact ⟨fun h => Or.inl h, fun h => by cases h with | inl h1 => exact h1 | inr h2 => nomatch h2⟩
  | @cons Rs R tail hDisjBase hDisjOthers hLaunchIn hLaunchFree hDistinct ih =>
    rcases ih with ⟨hCycPrev, hOrbPrev⟩
    let prev := buildRescueBundle hActBase tail
    have hDisjPrev : Disjoint (SetUnion B_base (unionRaidSet Rs)) (fun w => w ∈ R.blocks) :=
      disjoint_union hDisjBase hDisjOthers
    have hPrevFree : prev.graph.link R.launchBlk R.bridgeQuad = none :=
      prev.base_free R.launchBlk R.bridgeQuad hLaunchIn hLaunchFree hDistinct
    have hRootInPrev : SetUnion B_base (unionRaidSet Rs) c_root.1 :=
      Or.inl ((hOrbBase c_root).mp ⟨0, hCycBase.pos, rfl⟩)
    have hLaunchOnPrev : ∃ d, d < L_base + 4 * totalRaidBlocks Rs ∧
        iter (nextCell prev.graph) d c_root = (R.launchBlk, R.bridgeQuad) :=
      (hOrbPrev (R.launchBlk, R.bridgeQuad)).mpr (Or.inl hLaunchIn)
    obtain ⟨_, hCycMerged, _, _, _, _, _, _, hOrbMerged⟩ :=
      raid_detour_splicing prev.graph R.graph
        (SetUnion B_base (unionRaidSet Rs)) R.blocks
        prev.active R.isTree hDisjPrev
        c_root (L_base + 4 * totalRaidBlocks Rs)
        hCycPrev hRootInPrev
        R.launchBlk R.entryBlk R.bridgeQuad
        hLaunchOnPrev R.entry_mem hPrevFree R.entry_free
    have hLenEq : (L_base + 4 * totalRaidBlocks Rs) + 4 * R.blocks.length =
                  L_base + 4 * totalRaidBlocks (R :: Rs) := by
      dsimp only [totalRaidBlocks]
      omega
    dsimp only [buildRescueBundle]
    rw [← hLenEq]
    refine ⟨hCycMerged, fun c => ?_⟩
    exact (hOrbMerged c).trans (by
      rw [hOrbPrev c]
      dsimp only [unionRaidSet, SetUnion]
      constructor
      · intro h
        rcases h with (hB | hRs) | hR
        · exact Or.inl hB
        · exact Or.inr (Or.inr hRs)
        · exact Or.inr (Or.inl hR)
      · intro h
        rcases h with hB | (hR | hRs)
        · exact Or.inl (Or.inl hB)
        · exact Or.inr hR
        · exact Or.inl (Or.inr hRs))

/-- When `T_core ⊆ U` and `⋃ S_i = U \ T_core`, `(V \ U) ∪ ⋃ S_i = V \ T_core` identically! -/
theorem rescue_blocks_eq_noncore {B : Type} [DecidableEq B]
    {U core : BlockSet B} {Rs : List (RaidSpec B)}
    (hSubCore : Subset core U)
    (hCover : ∀ b, SetDiff U core b ↔ unionRaidSet Rs b) :
    ∀ b : B, SetUnion (fun x => ¬ U x) (unionRaidSet Rs) b ↔ ¬ core b := by
  intro b
  unfold SetUnion
  rw [← hCover b]
  unfold SetDiff
  constructor
  · intro h
    cases h with
    | inl hNotU => exact fun hCore => hNotU (hSubCore b hCore)
    | inr hDiff => exact hDiff.2
  · intro hNotCore
    cases Classical.em (U b) with
    | inl hUb => exact Or.inr ⟨hUb, hNotCore⟩
    | inr hNotUb => exact Or.inl hNotUb

/-! ## Section 3: Concrete Grid Instantiation on `GridBlock m` (Theorem 3.4) -/

private def eraseFirst {α : Type} [DecidableEq α] (v : α) : List α → List α
  | []      => []
  | x :: xs => if x = v then xs else x :: eraseFirst v xs

private theorem mem_eraseFirst_iff {α : Type} [DecidableEq α] {v : α} :
    ∀ {xs : List α}, ListNodup xs → ∀ x, x ∈ eraseFirst v xs ↔ (x ∈ xs ∧ x ≠ v)
  | [], _, x => by simp [eraseFirst]
  | a :: as, ListNodup.cons ha has, x => by
    unfold eraseFirst
    if hav : a = v then
      subst hav
      simp only [↓reduceIte, List.mem_cons]
      exact ⟨fun hx => ⟨Or.inr hx, fun hxa => ha (hxa ▸ hx)⟩,
             fun ⟨hm, hne⟩ => by cases hm with | inl h => exact False.elim (hne h) | inr h => exact h⟩
    else
      simp only [hav, ↓reduceIte, List.mem_cons]
      rw [mem_eraseFirst_iff has x]
      constructor
      · intro h; cases h with
        | inl hxa => subst hxa; exact ⟨Or.inl rfl, hav⟩
        | inr hr => exact ⟨Or.inr hr.1, hr.2⟩
      · rintro ⟨hm, hne⟩; cases hm with
        | inl hxa => exact Or.inl hxa
        | inr hr => exact Or.inr ⟨hr, hne⟩

private theorem nodup_eraseFirst {α : Type} [DecidableEq α] {v : α} :
    ∀ {xs : List α}, ListNodup xs → ListNodup (eraseFirst v xs)
  | [], _ => ListNodup.nil
  | a :: as, ListNodup.cons ha has => by
    unfold eraseFirst
    if hav : a = v then
      simp only [hav, ↓reduceIte]; exact has
    else
      simp only [hav, ↓reduceIte]
      refine ListNodup.cons ?_ (nodup_eraseFirst has)
      intro hm
      exact ha ((mem_eraseFirst_iff has a).mp hm).1

private theorem length_eraseFirst {α : Type} [DecidableEq α] {v : α} :
    ∀ {xs : List α}, v ∈ xs → (eraseFirst v xs).length + 1 = xs.length
  | [], h => nomatch h
  | a :: as, h => by
    unfold eraseFirst
    if hav : a = v then
      simp [hav]
    else
      simp only [List.mem_cons] at h
      cases h with
      | inl heq => exact False.elim (hav heq.symm)
      | inr has =>
        simp only [hav, ↓reduceIte, List.length_cons]
        have ih := length_eraseFirst has
        omega

/-- Two `ListNodup` lists containing the exact same elements have equal length. -/
theorem nodup_length_eq_of_mem_iff {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, ListNodup xs → ListNodup ys →
      (∀ z, z ∈ xs ↔ z ∈ ys) → xs.length = ys.length
  | [], ys, _, _, hiff => by
    cases ys with
    | nil => rfl
    | cons y rest =>
      have hy := (hiff y).mpr (List.Mem.head rest)
      nomatch hy
  | x :: xs, ys, ListNodup.cons hx hxs, hys, hiff => by
    have hx_ys : x ∈ ys := (hiff x).mp (List.Mem.head xs)
    have hlen_ys := length_eraseFirst hx_ys
    have ih := nodup_length_eq_of_mem_iff hxs (nodup_eraseFirst hys) (fun z => by
      rw [mem_eraseFirst_iff (v := x) hys z, ← hiff z, List.mem_cons]
      constructor
      · intro hz; exact ⟨Or.inr hz, fun hzx => hx (by rw [← hzx]; exact hz)⟩
      · rintro ⟨hm, hne⟩; cases hm with
        | inl hzx => exact False.elim (hne hzx)
        | inr hrest => exact hrest)
    simp only [List.length_cons]
    omega

private theorem nodup_append_disj {α : Type} :
    ∀ {xs ys : List α}, ListNodup xs → ListNodup ys →
      (∀ x, x ∈ xs → x ∉ ys) → ListNodup (xs ++ ys)
  | [], _, _, hys, _ => hys
  | x :: xs, ys, ListNodup.cons hx hxs, hys, hdisj => by
    simp only [List.cons_append]
    refine ListNodup.cons ?_ (nodup_append_disj hxs hys (fun z hz => hdisj z (List.Mem.tail x hz)))
    rw [List.mem_append]
    intro hm
    cases hm with
    | inl h1 => exact hx h1
    | inr h2 => exact hdisj x (List.Mem.head xs) h2

theorem nodup_concatRaidBlocks {B : Type} [DecidableEq B]
    {B_base : BlockSet B} {G_base : BlockGraph B} :
    ∀ {Rs : List (RaidSpec B)}, ValidRaidChain B_base G_base Rs →
      ListNodup (concatRaidBlocks Rs)
  | [], ValidRaidChain.nil => ListNodup.nil
  | _ :: Rs, ValidRaidChain.cons R tail _ hDisjOthers _ _ _ => by
    unfold concatRaidBlocks
    apply nodup_append_disj R.isTree.nodup (nodup_concatRaidBlocks tail)
    intro x hxR hxRs
    exact hDisjOthers x ((mem_concatRaidBlocks_iff Rs x).mp hxRs) hxR

theorem chain_disjoint_base {B : Type} [DecidableEq B]
    {B_base : BlockSet B} {G_base : BlockGraph B} :
    ∀ {Rs : List (RaidSpec B)}, ValidRaidChain B_base G_base Rs →
      Disjoint B_base (unionRaidSet Rs)
  | [], ValidRaidChain.nil => fun _ _ hF => nomatch hF
  | _ :: _, ValidRaidChain.cons R tail hDisjBase _ _ _ _ => by
    intro b hb hUnion
    cases hUnion with
    | inl hR => exact hDisjBase b hb hR
    | inr hRs => exact chain_disjoint_base tail b hb hRs

/-- Every raid in `Rs` uses 4-adjacent grid walls internally and at its bridge edge. -/
def GridLegalRaidChain {m : Nat} : List (RaidSpec (GridBlock m)) → Prop
  | []      => True
  | R :: Rs =>
      GridLegalGraph R.graph ∧
      IsGridStep R.launchBlk R.bridgeQuad R.entryBlk ∧
      GridLegalRaidChain Rs

theorem gridLegal_spliceRaidGraph {m : Nat}
    {G_C G_S : BlockGraph (GridBlock m)}
    {B_C : BlockSet (GridBlock m)} {s_blocks : List (GridBlock m)}
    (hActC : ActiveIn G_C B_C) (hTreeS : InductiveBlockTree s_blocks G_S)
    (hDisj : Disjoint B_C (fun w => w ∈ s_blocks))
    {u v : GridBlock m} {q : Quad}
    (hu_in_C : B_C u) (hv_in_S : v ∈ s_blocks)
    (hu_free : G_C.link u q = none) (hv_free : G_S.link v (qOpp q) = none)
    (hLegC : GridLegalGraph G_C) (hLegS : GridLegalGraph G_S)
    (hStep : IsGridStep u q v) :
    GridLegalGraph
      (spliceRaidGraph G_C G_S B_C s_blocks hActC hTreeS hDisj
        u v q hu_in_C hv_in_S hu_free hv_free) := by
  intro b q' b' hlink
  dsimp only [spliceRaidGraph, addEdge, unionBlockGraph] at hlink
  if h1 : b = u ∧ q' = q then
    rw [if_pos h1] at hlink
    injection hlink with hvb'
    rw [h1.1, h1.2, ← hvb']
    exact hStep
  else if h2 : b = v ∧ q' = qOpp q then
    rw [if_neg h1, if_pos h2] at hlink
    injection hlink with hub'
    rw [h2.1, h2.2, ← hub']
    exact isGridStep_symm hStep
  else
    rw [if_neg h1, if_neg h2] at hlink
    cases hg1 : G_C.link b q' with
    | some w =>
      rw [hg1] at hlink
      injection hlink with hwb'
      subst hwb'
      exact hLegC b q' w hg1
    | none =>
      rw [hg1] at hlink
      exact hLegS b q' b' hlink

theorem gridLegal_buildRescueBundle {m : Nat}
    {B_base : BlockSet (GridBlock m)} {G_base : BlockGraph (GridBlock m)}
    (hActBase : ActiveIn G_base B_base) (hLegBase : GridLegalGraph G_base) :
    ∀ {Rs : List (RaidSpec (GridBlock m))}
      (chain : ValidRaidChain B_base G_base Rs),
      GridLegalRaidChain Rs →
      GridLegalGraph (buildRescueBundle hActBase chain).graph
  | [], ValidRaidChain.nil, _ => by
    dsimp only [buildRescueBundle]
    exact hLegBase
  | _ :: _, ValidRaidChain.cons R tail hDisjBase hDisjOthers hLaunchIn hLaunchFree hDistinct,
      ⟨hLegR, hStepR, hLegTail⟩ => by
    dsimp only [buildRescueBundle]
    exact gridLegal_spliceRaidGraph
      (buildRescueBundle hActBase tail).active
      R.isTree
      (disjoint_union hDisjBase hDisjOthers)
      (Or.inl hLaunchIn)
      R.entry_mem
      ((buildRescueBundle hActBase tail).base_free R.launchBlk R.bridgeQuad hLaunchIn hLaunchFree hDistinct)
      R.entry_free
      (gridLegal_buildRescueBundle hActBase hLegBase tail hLegTail)
      hLegR
      hStepR

theorem activeIn_parentTreeGraph {B : Type} [DecidableEq B] (T : ParentTreeSpec B) :
    ActiveIn T.toBlockGraph (fun b => b ∈ T.bs) := by
  intro u q v hlink
  dsimp only [ParentTreeSpec.toBlockGraph] at hlink
  if hu : u ∈ T.bs then
    rw [if_pos hu] at hlink
    cases hf : findChildAtWall T.par u q T.bs with
    | some c =>
      rw [hf] at hlink
      injection hlink with hcv
      subst hcv
      have ⟨hc_mem, _⟩ :=
        (findChildAtWall_some_iff
          (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ u q) c).mp hf
      exact ⟨hu, hc_mem⟩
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
          exact ⟨hu, hcond.2⟩
        else
          rw [if_neg hcond] at hlink
          nomatch hlink
  else
    rw [if_neg hu] at hlink
    nomatch hlink

/--
**Theorem 3.4 (`pass1_rescue_theorem`)**:
On the `m × m` block grid `GridBlock m = Fin m × Fin m` (`ValidMasterParams m margin`):
Suppose `U ⊇ T_core` is `RibConvex` and disjoint from `Gamma_outer`, and pairwise-disjoint
grid-legal raid trees `S₁, ..., S_k` inside `U \ T_core` partition `U \ T_core` and each
attach by a single grid edge to `T_master \ U`. Then:
1. `T_rescue = (T_master \ U) ∪ ⋃_{i=1}^k S_i` induces a single `SimpleCycle` `C_rescue`
   of exact length `4 * |V \ T_core|` visiting 100% of the cells of `V \ T_core` (zero
   cells in `T_core`), with every step moving by Manhattan distance `1` on the `2m × 2m` grid.
2. Any snake `body` in monotone cyclic order along `C_rescue` (`MonotoneOnCycle C_rescue body`)
   has `occ(T_core) = 0`, `NoDup body`, and **never self-collides on any step**:
   - On any non-eating step — **including at full occupancy `body.length = |C_rescue|`**
     (where `newHead` is the exact vacating tail cell `body[body.length - 1]`) — `newHead`
     never hits `body.take (body.length - 1)`.
   - Across any mixed schedule of eating and non-eating steps (`advanceCycleMixed`),
     `MonotoneOnCycle C_rescue` and `NoDup` hold at every step `t : Nat`.
-/
theorem pass1_rescue_theorem {m margin : Nat} (h : ValidMasterParams m margin)
    (U : BlockSet (GridBlock m)) [DecidablePred U]
    (hConv : (masterRibTree m margin h).RibConvex U)
    (hSubCore : Subset (T_core m margin) U)
    (hOuter : Disjoint U (Gamma_outer m))
    (Rs : List (RaidSpec (GridBlock m)))
    (chain : ValidRaidChain (fun b => ¬ U b)
      (complementParentTreeSpec m margin h U hConv
        ((masterRibTree m margin h).coreConsistent_of_subset hSubCore) hOuter).toBlockGraph
      Rs)
    (hLegalRaids : GridLegalRaidChain Rs)
    (hCover : ∀ b, SetDiff U (T_core m margin) b ↔ unionRaidSet Rs b) :
    let hCore := (masterRibTree m margin h).coreConsistent_of_subset hSubCore
    let T_out := complementParentTreeSpec m margin h U hConv hCore hOuter
    let hActOut : ActiveIn T_out.toBlockGraph (fun b => ¬ U b) :=
      activeIn_mono (activeIn_parentTreeGraph T_out)
        (fun b hb => (mem_blocksOutside_iff U b).mp hb)
    let G_rescue := (buildRescueBundle hActOut chain).graph
    let r₀ : BlockCell (GridBlock m) := (masterRoot m h, ⟨0, by decide⟩)
    ∃ (C_rescue : SimpleCycle (BlockCell (GridBlock m))),
      IsCycle (nextCell G_rescue) r₀ (4 * (blocksOutside m (T_core m margin)).length) ∧
      (∀ t : Nat, C_rescue.cellAt t = iter (nextCell G_rescue) t r₀) ∧
      -- 1. Exact cycle length `4 * |V \ T_core|` and exact cell coverage `V \ T_core`
      C_rescue.cells.length = 4 * (blocksOutside m (T_core m margin)).length ∧
      (∀ c : BlockCell (GridBlock m), c ∈ C_rescue.cells ↔ ¬ T_core m margin c.1) ∧
      -- 2. Every step along `G_rescue` is a 4-neighbor Manhattan-1 move on `2m × 2m`
      (∀ c : BlockCell (GridBlock m),
        manhattan2D (cellCoords c) (cellCoords (nextCell G_rescue c)) = 1) ∧
      -- 3. Universal collision-freedom for any monotone-ordered snake on `C_rescue`
      (∀ (body : List (BlockCell (GridBlock m))) (hMono : MonotoneOnCycle C_rescue body)
         (h_idx : Nat) (_hHead : body[0]'hMono.nonempty = C_rescue.cellAt h_idx),
        (∀ c, c ∈ body → ¬ T_core m margin c.1) ∧
        NoDup body ∧
        C_rescue.cellAt (h_idx + 1) ∉ body.take (body.length - 1) ∧
        (body.length = C_rescue.cells.length →
          C_rescue.cellAt (h_idx + 1) =
            body[body.length - 1]'(Nat.sub_lt hMono.nonempty (by decide))) ∧
        (∀ (appleAt : Nat → Bool) (t : Nat),
          NoDup (advanceCycleMixed C_rescue h_idx appleAt t body))) := by
  intro hCore T_out hActOut G_rescue r₀
  have hComp := master_complement_cycle h U hConv hCore hOuter
  have hCycOut := hComp.1
  have hOrbOut := hComp.2.1
  have hResPair := rescue_chain_isCycle hActOut hCycOut hOrbOut chain
  have hCycResRaw := hResPair.1
  have hOrbResRaw := hResPair.2
  -- Prove `(blocksOutside m U).length + totalRaidBlocks Rs = (blocksOutside m (T_core m margin)).length`
  have hDisjBaseRaids : Disjoint (fun b => ¬ U b) (unionRaidSet Rs) :=
    chain_disjoint_base chain
  have hCombNodup : ListNodup (blocksOutside m U ++ concatRaidBlocks Rs) := by
    apply nodup_append_disj (nodup_blocksOutside m U) (nodup_concatRaidBlocks chain)
    intro x hxOut hxRaids
    exact hDisjBaseRaids x
      ((mem_blocksOutside_iff U x).mp hxOut)
      ((mem_concatRaidBlocks_iff Rs x).mp hxRaids)
  have hNonCoreEq := rescue_blocks_eq_noncore hSubCore hCover
  have hBlockCountEq :
      (blocksOutside m U).length + totalRaidBlocks Rs =
        (blocksOutside m (T_core m margin)).length := by
    rw [← concatRaidBlocks_length Rs, ← List.length_append]
    apply nodup_length_eq_of_mem_iff hCombNodup (nodup_blocksOutside m (T_core m margin))
    intro b
    rw [List.mem_append, mem_blocksOutside_iff U b, mem_concatRaidBlocks_iff Rs b,
        mem_blocksOutside_iff (T_core m margin) b]
    exact hNonCoreEq b
  have hLenMul :
      4 * (blocksOutside m U).length + 4 * totalRaidBlocks Rs =
        4 * (blocksOutside m (T_core m margin)).length := by
    omega
  have hCycRescue : IsCycle (nextCell G_rescue) r₀
      (4 * (blocksOutside m (T_core m margin)).length) := by
    rw [← hLenMul]
    exact hCycResRaw
  refine ⟨hCycRescue.toSimpleCycle, hCycRescue, hCycRescue.toSimpleCycle_cellAt,
          hCycRescue.toSimpleCycle_length, ?_, ?_, ?_⟩
  · intro c
    rw [hCycRescue.mem_toSimpleCycle_iff c, ← hLenMul]
    exact (hOrbResRaw c).trans (hNonCoreEq c.1)
  · have hLegOut := complementGraph_gridLegal h U hConv hCore hOuter
    have hLegRes := gridLegal_buildRescueBundle hActOut hLegOut chain hLegalRaids
    exact nextCell_manhattan_one hLegRes
  · intro body hMono h_idx hHead
    have hAllNotCore : ∀ c, c ∈ body → ¬ T_core m margin c.1 := by
      intro c hcBody
      have hcCyc := hMono.all_in_cycle c hcBody
      rw [hCycRescue.mem_toSimpleCycle_iff c, ← hLenMul] at hcCyc
      exact (hNonCoreEq c.1).mp ((hOrbResRaw c).mp hcCyc)
    obtain ⟨hAvoid, _, _, _⟩ := hMono.step_safe hHead
    refine ⟨hAllNotCore, hMono.nodup, hAvoid, ?_, ?_⟩
    · intro hFull
      exact (hMono.full_length_steps_into_tail hFull hHead).1
    · intro appleAt t
      obtain ⟨_, _, hNodupT, _⟩ := hMono.mixed_schedule_safe hHead appleAt t
      exact hNodupT

theorem coreGraph_gridLegal {m margin : Nat} (h : ValidMasterParams m margin) :
    GridLegalGraph (coreParentTreeSpec m margin h).toBlockGraph := by
  intro u q v hlink
  let T := coreParentTreeSpec m margin h
  change T.toBlockGraph.link u q = some v at hlink
  dsimp only [ParentTreeSpec.toBlockGraph] at hlink
  if hu : u ∈ T.bs then
    rw [if_pos hu] at hlink
    cases hf : findChildAtWall T.par u q T.bs with
    | some c =>
      rw [hf] at hlink
      injection hlink with hcv
      subst hcv
      have ⟨hc_mem, hparc⟩ :=
        (findChildAtWall_some_iff
          (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ u q) c).mp hf
      change coreInternalParent m margin h c = some (u, q) at hparc
      unfold coreInternalParent at hparc
      if hcr : c = coreBridgeInner m margin h then
        simp [hcr] at hparc
      else
        have hcCore : T_core m margin c := (mem_coreBlocksList_iff m margin c).mp hc_mem
        rw [if_neg hcr, if_pos hcCore] at hparc
        exact (masterRibParentDir_step_and_depth h hparc).1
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
          change coreInternalParent m margin h u = some (p, q₀) at hpu
          unfold coreInternalParent at hpu
          if hur : u = coreBridgeInner m margin h then
            simp [hur] at hpu
          else
            have huCore : T_core m margin u := (mem_coreBlocksList_iff m margin u).mp hu
            rw [if_neg hur, if_pos huCore] at hpu
            rw [hcond.1]
            exact isGridStep_symm (masterRibParentDir_step_and_depth h hpu).1
        else
          rw [if_neg hcond] at hlink
          nomatch hlink
  else
    rw [if_neg hu] at hlink
    nomatch hlink

theorem coreBridge_isGridStep {m margin : Nat} (h : ValidMasterParams m margin) :
    IsGridStep (coreBridgeOuter m margin h) ⟨2, by decide⟩ (coreBridgeInner m margin h) := by
  unfold IsGridStep coreBridgeOuter coreBridgeInner cSpine
  have h1 := h.1
  have h2 := h.2
  dsimp only
  omega

/--
**Core-Bridge Re-enablement Theorem (`rescue_graft_core_bridge`)**:
Re-enabling the unique bridge edge `e_bridge = {(y₀, c_spine - 1), (y₀, c_spine)}`
splices `T_core` (`coreParentTreeSpec m margin h`) into any grid-legal spanning cycle
`G_rescue` on `V \ T_core` (provided the East bridge wall of `(y₀, c_spine - 1)` is unused
in `G_rescue`), producing a single Hamiltonian `IsCycle` of full grid length `4 * (m * m)`
visiting all `4 * m²` cells of `Fin m × Fin m` with exact Manhattan-1 cell steps!
-/
theorem rescue_graft_core_bridge {m margin : Nat} (h : ValidMasterParams m margin)
    (G_rescue : BlockGraph (GridBlock m))
    (hActRes : ActiveIn G_rescue (fun b => ¬ T_core m margin b))
    (hLegRes : GridLegalGraph G_rescue)
    (r₀ : BlockCell (GridBlock m))
    (hRootNotCore : ¬ T_core m margin r₀.1)
    (hCycRes : IsCycle (nextCell G_rescue) r₀
      (4 * (blocksOutside m (T_core m margin)).length))
    (hOrbRes : ∀ c : BlockCell (GridBlock m),
      (∃ t, t < 4 * (blocksOutside m (T_core m margin)).length ∧
        iter (nextCell G_rescue) t r₀ = c) ↔ ¬ T_core m margin c.1)
    (hBridgeFree : G_rescue.link (coreBridgeOuter m margin h) ⟨2, by decide⟩ = none) :
    ∃ G_full : BlockGraph (GridBlock m),
      IsCycle (nextCell G_full) r₀ (4 * (m * m)) ∧
      (∀ c : BlockCell (GridBlock m),
        ∃ t, t < 4 * (m * m) ∧ iter (nextCell G_full) t r₀ = c) ∧
      (∀ c : BlockCell (GridBlock m),
        manhattan2D (cellCoords c) (cellCoords (nextCell G_full c)) = 1) := by
  let TCore := coreParentTreeSpec m margin h
  obtain ⟨bsCore, GCore, hTreeCore, hLenCore, hMemCore, hLinkCore⟩ :=
    TCore.exists_inductiveBlockTree
  have hLegCore : GridLegalGraph GCore := by
    intro u q v hlink
    rw [hLinkCore] at hlink
    exact coreGraph_gridLegal h u q v hlink
  have hDisj : Disjoint (fun b => ¬ T_core m margin b) (fun w => w ∈ bsCore) := by
    intro b hNotCore hw
    have hwCore : T_core m margin b :=
      (mem_coreBlocksList_iff m margin b).mp ((hMemCore b).mp hw)
    exact hNotCore hwCore
  have hInnerInBs : coreBridgeInner m margin h ∈ bsCore :=
    (hMemCore _).mpr ((mem_coreBlocksList_iff m margin _).mpr (coreBridgeInner_in_core h))
  have hInnerWestFree : GCore.link (coreBridgeInner m margin h) (qOpp ⟨2, by decide⟩) = none := by
    rw [hLinkCore]
    have hOpp2 : (qOpp ⟨2, by decide⟩ : Quad) = ⟨0, by decide⟩ := rfl
    rw [hOpp2]
    dsimp only [ParentTreeSpec.toBlockGraph]
    have hInTCore : coreBridgeInner m margin h ∈ TCore.bs := TCore.root_mem
    rw [if_pos hInTCore]
    have hNoWestChild :
        findChildAtWall TCore.par (coreBridgeInner m margin h) ⟨0, by decide⟩ TCore.bs = none := by
      cases hf : findChildAtWall TCore.par (coreBridgeInner m margin h) ⟨0, by decide⟩ TCore.bs with
      | none => rfl
      | some c =>
        have ⟨hc_mem, hparc⟩ :=
          (findChildAtWall_some_iff
            (fun b₁ hb₁ b₂ hb₂ => TCore.wall_unique b₁ hb₁ b₂ hb₂ _ _) c).mp hf
        change coreInternalParent m margin h c = some (coreBridgeInner m margin h, ⟨0, by decide⟩) at hparc
        unfold coreInternalParent at hparc
        if hcr : c = coreBridgeInner m margin h then
          simp [hcr] at hparc
        else
          have hcCore : T_core m margin c := (mem_coreBlocksList_iff m margin c).mp hc_mem
          rw [if_neg hcr, if_pos hcCore] at hparc
          have ⟨hStep, _⟩ := masterRibParentDir_step_and_depth h hparc
          unfold IsGridStep coreBridgeInner at hStep
          dsimp only at hStep
          unfold T_core at hcCore
          unfold cSpine at hStep
          unfold cSpine cTip at hcCore
          omega
    rw [hNoWestChild]
    dsimp only
    have hRootPar : TCore.par (coreBridgeInner m margin h) = none := TCore.root_par
    rw [hRootPar]
  have hOuterOnRes : ∃ d, d < 4 * (blocksOutside m (T_core m margin)).length ∧
      iter (nextCell G_rescue) d r₀ = (coreBridgeOuter m margin h, ⟨2, by decide⟩) :=
    (hOrbRes _).mpr (coreBridgeOuter_not_in_core h)
  let G_full := spliceRaidGraph G_rescue GCore
    (fun b => ¬ T_core m margin b) bsCore
    hActRes hTreeCore hDisj
    (coreBridgeOuter m margin h) (coreBridgeInner m margin h) ⟨2, by decide⟩
    (coreBridgeOuter_not_in_core h) hInnerInBs hBridgeFree hInnerWestFree
  have hLegFull : GridLegalGraph G_full :=
    gridLegal_spliceRaidGraph hActRes hTreeCore hDisj
      (coreBridgeOuter_not_in_core h) hInnerInBs hBridgeFree hInnerWestFree
      hLegRes hLegCore (coreBridge_isGridStep h)
  obtain ⟨_, hCycFullRaw, _, _, _, _, _, _, hOrbFullRaw⟩ :=
    raid_detour_splicing G_rescue GCore
      (fun b => ¬ T_core m margin b) bsCore
      hActRes hTreeCore hDisj
      r₀ (4 * (blocksOutside m (T_core m margin)).length)
      hCycRes hRootNotCore
      (coreBridgeOuter m margin h) (coreBridgeInner m margin h) ⟨2, by decide⟩
      hOuterOnRes hInnerInBs hBridgeFree hInnerWestFree
  -- Partition count: `|V \ T_core| + |T_core| = m * m`
  have hPartCount :
      (blocksOutside m (T_core m margin)).length + bsCore.length = m * m := by
    rw [hLenCore]
    change (blocksOutside m (T_core m margin)).length + (coreBlocksList m margin).length = m * m
    rw [← List.length_append, ← allGridBlocks_length m]
    have hNodupPart : ListNodup (blocksOutside m (T_core m margin) ++ coreBlocksList m margin) := by
      apply nodup_append_disj
        (nodup_blocksOutside m (T_core m margin))
        (nodup_coreBlocksList m margin)
      intro x hx1 hx2
      exact ((mem_blocksOutside_iff (T_core m margin) x).mp hx1)
        ((mem_coreBlocksList_iff m margin x).mp hx2)
    apply nodup_length_eq_of_mem_iff hNodupPart (nodup_allGridBlocks m)
    intro b
    rw [List.mem_append, mem_blocksOutside_iff (T_core m margin) b, mem_coreBlocksList_iff m margin b]
    exact ⟨fun _ => mem_allGridBlocks m b, fun _ =>
      match Classical.em (T_core m margin b) with
      | Or.inl hC => Or.inr hC
      | Or.inr hNC => Or.inl hNC⟩
  have hFullLen :
      4 * (blocksOutside m (T_core m margin)).length + 4 * bsCore.length = 4 * (m * m) := by
    omega
  rw [hFullLen] at hCycFullRaw hOrbFullRaw
  refine ⟨G_full, hCycFullRaw, fun c => (hOrbFullRaw c).mpr ?_, nextCell_manhattan_one hLegFull⟩
  cases Classical.em (T_core m margin c.1) with
  | inl hCoreC =>
    exact Or.inr ((hMemCore c.1).mpr ((mem_coreBlocksList_iff m margin c.1).mpr hCoreC))
  | inr hNotCoreC =>
    exact Or.inl ((hOrbRes c).mpr hNotCoreC)

/--
**End-to-End Rescue + Core-Graft Composition (`pass1_rescue_and_core_graft`)**:
Directly composes `pass1_rescue_theorem` and `rescue_graft_core_bridge` with zero extra bridge
hypotheses: because `G_rescue` is grid-legal and active strictly on `V \ T_core`, the East
bridge wall of `coreBridgeOuter` (whose unique East grid neighbor is `coreBridgeInner ∈ T_core`)
is automatically free in `G_rescue`. Consequently, any valid raid chain covering `U \ T_core`
induces both the collision-free rescue cycle `C_rescue` on `V \ T_core` and, upon re-enabling
`e_bridge`, a full `4 * m²`-cell Manhattan-1 Hamiltonian cycle `G_full` on the entire grid.
-/
theorem pass1_rescue_and_core_graft {m margin : Nat} (h : ValidMasterParams m margin)
    (U : BlockSet (GridBlock m)) [DecidablePred U]
    (hConv : (masterRibTree m margin h).RibConvex U)
    (hSubCore : Subset (T_core m margin) U)
    (hOuter : Disjoint U (Gamma_outer m))
    (Rs : List (RaidSpec (GridBlock m)))
    (chain : ValidRaidChain (fun b => ¬ U b)
      (complementParentTreeSpec m margin h U hConv
        ((masterRibTree m margin h).coreConsistent_of_subset hSubCore) hOuter).toBlockGraph
      Rs)
    (hLegalRaids : GridLegalRaidChain Rs)
    (hCover : ∀ b, SetDiff U (T_core m margin) b ↔ unionRaidSet Rs b) :
    let hCore := (masterRibTree m margin h).coreConsistent_of_subset hSubCore
    let T_out := complementParentTreeSpec m margin h U hConv hCore hOuter
    let hActOut : ActiveIn T_out.toBlockGraph (fun b => ¬ U b) :=
      activeIn_mono (activeIn_parentTreeGraph T_out)
        (fun b hb => (mem_blocksOutside_iff U b).mp hb)
    let G_rescue := (buildRescueBundle hActOut chain).graph
    let r₀ : BlockCell (GridBlock m) := (masterRoot m h, ⟨0, by decide⟩)
    G_rescue.link (coreBridgeOuter m margin h) ⟨2, by decide⟩ = none ∧
    ∃ G_full : BlockGraph (GridBlock m),
      IsCycle (nextCell G_full) r₀ (4 * (m * m)) ∧
      (∀ c : BlockCell (GridBlock m),
        ∃ t, t < 4 * (m * m) ∧ iter (nextCell G_full) t r₀ = c) ∧
      (∀ c : BlockCell (GridBlock m),
        manhattan2D (cellCoords c) (cellCoords (nextCell G_full c)) = 1) := by
  intro hCore T_out hActOut G_rescue r₀
  have hNonCoreEq := rescue_blocks_eq_noncore hSubCore hCover
  have hActRes : ActiveIn G_rescue (fun b => ¬ T_core m margin b) :=
    activeIn_mono (buildRescueBundle hActOut chain).active
      (fun b hb => (hNonCoreEq b).mp hb)
  have hLegOut := complementGraph_gridLegal h U hConv hCore hOuter
  have hLegRes : GridLegalGraph G_rescue :=
    gridLegal_buildRescueBundle hActOut hLegOut chain hLegalRaids
  have hBridgeFree : G_rescue.link (coreBridgeOuter m margin h) ⟨2, by decide⟩ = none := by
    cases hlnk : G_rescue.link (coreBridgeOuter m margin h) ⟨2, by decide⟩ with
    | none => rfl
    | some v =>
      have hStep := hLegRes (coreBridgeOuter m margin h) ⟨2, by decide⟩ v hlnk
      have hNotCoreV : ¬ T_core m margin v := (hActRes _ _ _ hlnk).2
      have hvEq : v = coreBridgeInner m margin h := by
        rcases v with ⟨vr, vc⟩
        unfold IsGridStep coreBridgeOuter cSpine at hStep
        unfold coreBridgeInner cSpine
        dsimp only at hStep ⊢
        have h1 := h.1
        have h2 := h.2
        apply Prod.ext
        · exact Fin.ext (by dsimp only; omega)
        · exact Fin.ext (by dsimp only; omega)
      rw [hvEq] at hNotCoreV
      exact False.elim (hNotCoreV (coreBridgeInner_in_core h))
  obtain ⟨C_res, hCycRes, hCellAt, hLenRes, hMemRes, _, _⟩ :=
    pass1_rescue_theorem h U hConv hSubCore hOuter Rs chain hLegalRaids hCover
  have hRootNotCore : ¬ T_core m margin r₀.1 := by
    intro hC
    exact hOuter r₀.1 (hSubCore r₀.1 hC) (masterRoot_in_outer h)
  have hOrbRes : ∀ c : BlockCell (GridBlock m),
      (∃ t, t < 4 * (blocksOutside m (T_core m margin)).length ∧
        iter (nextCell G_rescue) t r₀ = c) ↔ ¬ T_core m margin c.1 := by
    intro c
    rw [← hMemRes c]
    exact ⟨fun ⟨t, ht, heq⟩ => by
             rw [← heq, ← hCellAt t]
             have hmem : C_res.cellAt t ∈ C_res.cells := by
               unfold SimpleCycle.cellAt
               exact List.getElem_mem _
             exact hmem,
           fun hmem => by
             obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
             refine ⟨i, by rw [← hLenRes]; exact hi, ?_⟩
             rw [← hCellAt i]
             unfold SimpleCycle.cellAt
             have hmod : i % C_res.cells.length = i := Nat.mod_eq_of_lt hi
             simp [hmod, hget]⟩
  exact ⟨hBridgeFree,
    rescue_graft_core_bridge h G_rescue hActRes hLegRes r₀ hRootNotCore
      hCycRes hOrbRes hBridgeFree⟩

end SnakeProof
