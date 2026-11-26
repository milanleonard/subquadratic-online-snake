/-!
# SnakeProof.Basic

Core pure-Lean 4 formalization (zero Mathlib dependencies) of the safety
invariants for the Fixed-Master Zero-Sweep Tree-Raid Snake algorithm:

1. **Abstract Rooted Rib-Tree (`RibTree`) & `RibConvex`**:
   - **Theorem 1 (`parent_stays_outside`, `complement_connected`)**:
     If `U` is `RibConvex` (and respects the `core` leaf subtree, e.g. `Disjoint U T.core`
     or `Subset T.core U`), then every block `v ∉ U` has its parent outside `U` and
     admits a finite parent-chain path inside `V \ U` to `T.outer`.
     We also prove the unconditional version `complement_noncore_connected` for `V \ (U ∪ core)`.
   - **Theorem 2 (`union_tree_preserves_rib_convex`)**:
     Adjoining any set `S` closed downward into `U` (and disjoint from `T.outer`)
     preserves `RibConvex` and disjointness from `T.outer`.

2. **Ring-Buffer Cycle Flush (`SimpleCycle`, `advanceSnake`)**:
   - **Theorem 3 (`flush_all_in_cycle`, `flush_vacates_U`, `flush_vacates_U_diff_core`, `flush_nodup`)**:
     Taking `len` (or any `k ≥ len`) non-eating steps along a simple cycle `C`
     replaces 100% of the snake's cells with cells from `C` (leaving zero cells
     in any set disjoint from `C`, and preserving `NoDup` whenever `len < |C|`).

3. **2×2 Block Tour Bijection & Cycle Merging (`BlockGraph`, `nextCell`, `splice_merges_disjoint_cycles`)**:
   - Models the 4 quadrants `Fin 4`, local clockwise turn `q ↦ (q + 1) % 4`,
     and cross-wall swap involution across symmetric tree edges.
   - Proves `nextCell` is a `Bijection` (every cell has in-degree 1 and out-degree 1).
   - Proves the exact cycle-merging theorem: splicing a bridge edge between two
     disjoint cycles of lengths `L₁` and `L₂` produces a single simple cycle of
     length `L₁ + L₂` (yielding `4 * |V|` by induction on any tree of blocks).
-/

namespace SnakeProof

/-! ## Elementary Set Predicates -/

/-- A subset of `V`, represented as a predicate `V → Prop`. -/
abbrev BlockSet (V : Type) := V → Prop

def SetUnion {V : Type} (A B : BlockSet V) : BlockSet V := fun v => A v ∨ B v

def SetDiff {V : Type} (A B : BlockSet V) : BlockSet V := fun v => A v ∧ ¬ B v

def Disjoint {V : Type} (A B : BlockSet V) : Prop := ∀ v, A v → ¬ B v

def Subset {V : Type} (A B : BlockSet V) : Prop := ∀ v, A v → B v

theorem disjoint_union {V : Type} {A B C : BlockSet V}
    (hA : Disjoint A C) (hB : Disjoint B C) : Disjoint (SetUnion A B) C := by
  intro v hv hC
  cases hv with
  | inl hAv => exact hA v hAv hC
  | inr hBv => exact hB v hBv hC

/-! ## Part 1: Rooted Rib-Tree & Rib-Convexity -/

/--
Abstract rooted rib-tree on block vertices `V`:
- `outer` is the connected outer root spine (parentless vertices).
- `parent` points strictly upward in `depth` for every non-outer vertex (acyclic).
- `core` is a leaf subtree (closed downward under children).
-/
structure RibTree (V : Type) where
  outer                : BlockSet V
  core                 : BlockSet V
  parent               : V → Option V
  depth                : V → Nat
  outer_root           : ∀ v, outer v → parent v = none
  non_outer_has_parent : ∀ v, ¬ outer v → ∃ p, parent v = some p
  parent_depth_lt      : ∀ v p, parent v = some p → depth p < depth v
  core_downward        : ∀ v c, core v → parent c = some v → core c

namespace RibTree

variable {V : Type}

/-- `U` is rib-convex iff for every `v ∈ U \ core`, every child `c` of `v` is in `U`. -/
def RibConvex (T : RibTree V) (U : BlockSet V) : Prop :=
  ∀ v c, U v → ¬ T.core v → T.parent c = some v → U c

/--
`U` is consistent on `core` iff `U` does not cut across a parent-child edge
inside `core`. This holds automatically whenever `Disjoint U T.core` or
`Subset T.core U` (or whenever `T.core` is a single childless leaf).
-/
def CoreConsistent (T : RibTree V) (U : BlockSet V) : Prop :=
  ∀ v c, T.core v → U v → T.parent c = some v → U c

theorem coreConsistent_of_disjoint (T : RibTree V) {U : BlockSet V}
    (hDisj : Disjoint U T.core) : T.CoreConsistent U := by
  intro v _ hCore hUv _
  exact False.elim (hDisj v hUv hCore)

theorem coreConsistent_of_subset (T : RibTree V) {U : BlockSet V}
    (hSub : Subset T.core U) : T.CoreConsistent U := by
  intro v c hCore _ hPar
  exact hSub c (T.core_downward v c hCore hPar)

/--
`T.PathOutside U v` witnesses a finite parent-chain path from `v` to `T.outer`
whose every vertex lies in `V \ U`.
-/
inductive PathOutside (T : RibTree V) (U : BlockSet V) : V → Prop where
  | base (v : V) (hNotU : ¬ U v) (hOuter : T.outer v) : PathOutside T U v
  | step (v p : V) (hNotU : ¬ U v) (hPar : T.parent v = some p)
      (hRest : PathOutside T U p) : PathOutside T U v

/--
Unconditional step lemma outside `U ∪ core`: if `v ∉ U ∪ core` and `U` is
`RibConvex`, then `parent v` also lies outside `U ∪ core`.
-/
theorem parent_stays_outside_noncore (T : RibTree V) {U : BlockSet V}
    (hConv : T.RibConvex U) {v p : V}
    (hNotU : ¬ U v) (hNotCore : ¬ T.core v) (hPar : T.parent v = some p) :
    ¬ U p ∧ ¬ T.core p := by
  have hpNotCore : ¬ T.core p := fun hpCore =>
    hNotCore (T.core_downward p v hpCore hPar)
  have hpNotU : ¬ U p := fun hpU =>
    hNotU (hConv p v hpU hpNotCore hPar)
  exact ⟨hpNotU, hpNotCore⟩

/--
**Theorem 1a (`parent_stays_outside`)**:
If `U` is `RibConvex` and `CoreConsistent`, then for every `v ∉ U`, its parent
(if any) is also not in `U`.
-/
theorem parent_stays_outside (T : RibTree V) {U : BlockSet V}
    (hConv : T.RibConvex U) (hCore : T.CoreConsistent U)
    {v p : V} (hNotU : ¬ U v) (hPar : T.parent v = some p) : ¬ U p := by
  intro hpU
  cases Classical.em (T.core p) with
  | inl hpCore => exact hNotU (hCore p v hpCore hpU hPar)
  | inr hpNotCore => exact hNotU (hConv p v hpU hpNotCore hPar)

private theorem complement_connected_aux (T : RibTree V) (U : BlockSet V)
    (hStep : ∀ v p, ¬ U v → T.parent v = some p → ¬ U p) :
    ∀ (n : Nat) (v : V), T.depth v ≤ n → ¬ U v → T.PathOutside U v
  | 0, v, hdepth, hNotU => by
    cases Classical.em (T.outer v) with
    | inl hOuter => exact PathOutside.base v hNotU hOuter
    | inr hNotOuter =>
      cases T.non_outer_has_parent v hNotOuter with
      | intro p hPar =>
        have hlt : T.depth p < T.depth v := T.parent_depth_lt v p hPar
        omega
  | n + 1, v, hdepth, hNotU => by
    cases Classical.em (T.outer v) with
    | inl hOuter => exact PathOutside.base v hNotU hOuter
    | inr hNotOuter =>
      cases T.non_outer_has_parent v hNotOuter with
      | intro p hPar =>
        have hlt : T.depth p < T.depth v := T.parent_depth_lt v p hPar
        have hpNotU : ¬ U p := hStep v p hNotU hPar
        have hRest := complement_connected_aux T U hStep n p (by omega) hpNotU
        exact PathOutside.step v p hNotU hPar hRest

/--
**Theorem 1 (`complement_connected`)**:
If `U` is `RibConvex`, `CoreConsistent`, and disjoint from `T.outer`, then:
1. Every outer vertex remains in `V \ U`, and
2. Every vertex `v ∉ U` has a finite parent-chain path inside `V \ U` to `T.outer`.
Hence `T_master \ U` is a single connected rooted tree anchored at `T.outer`.
-/
theorem complement_connected (T : RibTree V) {U : BlockSet V}
    (hConv : T.RibConvex U) (hCore : T.CoreConsistent U)
    (hOuter : Disjoint U T.outer) :
    (∀ r, T.outer r → ¬ U r) ∧ (∀ v, ¬ U v → T.PathOutside U v) := by
  constructor
  · intro r hr hUr
    exact hOuter r hUr hr
  · intro v hNotU
    exact complement_connected_aux T U
      (fun x p hx hPar => T.parent_stays_outside hConv hCore hx hPar)
      (T.depth v) v (Nat.le_refl _) hNotU

/-- Corollary of Theorem 1 when `U` is disjoint from `T.core`. -/
theorem complement_connected_of_disjoint_core (T : RibTree V) {U : BlockSet V}
    (hConv : T.RibConvex U) (hDisjCore : Disjoint U T.core)
    (hOuter : Disjoint U T.outer) :
    ∀ v, ¬ U v → T.PathOutside U v :=
  (T.complement_connected hConv (T.coreConsistent_of_disjoint hDisjCore) hOuter).2

/-- Corollary of Theorem 1 when `T.core ⊆ U`. -/
theorem complement_connected_of_subset_core (T : RibTree V) {U : BlockSet V}
    (hConv : T.RibConvex U) (hSubCore : Subset T.core U)
    (hOuter : Disjoint U T.outer) :
    ∀ v, ¬ U v → T.PathOutside U v :=
  (T.complement_connected hConv (T.coreConsistent_of_subset hSubCore) hOuter).2

/-- Unconditional connectivity of `V \ (U ∪ core)` requiring only `RibConvex U`. -/
theorem complement_noncore_connected (T : RibTree V) {U : BlockSet V}
    (hConv : T.RibConvex U) :
    ∀ v, ¬ SetUnion U T.core v → T.PathOutside (SetUnion U T.core) v := by
  intro v hNot
  refine complement_connected_aux T (SetUnion U T.core) ?_ (T.depth v) v (Nat.le_refl _) hNot
  intro x p hx hPar
  have hxNotU : ¬ U x := fun h => hx (Or.inl h)
  have hxNotCore : ¬ T.core x := fun h => hx (Or.inr h)
  have ⟨hpNotU, hpNotCore⟩ := T.parent_stays_outside_noncore hConv hxNotU hxNotCore hPar
  intro hp
  cases hp with
  | inl h => exact hpNotU h
  | inr h => exact hpNotCore h

/--
**Theorem 2 (`union_tree_preserves_rib_convex`)**:
If `U` is `RibConvex` and `S` is closed downward into `U ∪ S` (every child of a
vertex in `S` lies in `U ∪ S`), then `U ∪ S` is `RibConvex`.
-/
theorem union_tree_preserves_rib_convex (T : RibTree V) {U S : BlockSet V}
    (hConvU : T.RibConvex U)
    (hClosedS : ∀ v c, S v → T.parent c = some v → SetUnion U S c) :
    T.RibConvex (SetUnion U S) := by
  intro v c hUS hNotCore hPar
  cases hUS with
  | inl hUv => exact Or.inl (hConvU v c hUv hNotCore hPar)
  | inr hSv => exact hClosedS v c hSv hPar

theorem union_tree_preserves_outer_disjoint (T : RibTree V) {U S : BlockSet V}
    (hOuterU : Disjoint U T.outer) (hOuterS : Disjoint S T.outer) :
    Disjoint (SetUnion U S) T.outer :=
  disjoint_union hOuterU hOuterS

theorem union_tree_preserves_core_disjoint (T : RibTree V) {U S : BlockSet V}
    (hCoreU : Disjoint U T.core) (hCoreS : Disjoint S T.core) :
    Disjoint (SetUnion U S) T.core :=
  disjoint_union hCoreU hCoreS

/-- Single-block raid step: adding a block `x` whose children are all in `U` preserves `RibConvex`. -/
theorem insert_leaf_preserves_rib_convex (T : RibTree V) {U : BlockSet V} {x : V}
    (hConvU : T.RibConvex U) (hChildren : ∀ c, T.parent c = some x → U c) :
    T.RibConvex (SetUnion U (fun v => v = x)) := by
  apply T.union_tree_preserves_rib_convex hConvU
  intro v c hv hPar
  subst hv
  exact Or.inl (hChildren c hPar)

/-- The union of two `RibConvex` sets is `RibConvex`. -/
theorem union_rib_convex (T : RibTree V) {U S : BlockSet V}
    (hU : T.RibConvex U) (hS : T.RibConvex S) :
    T.RibConvex (SetUnion U S) := by
  intro v c hUS hNotCore hPar
  cases hUS with
  | inl hUv => exact Or.inl (hU v c hUv hNotCore hPar)
  | inr hSv => exact Or.inr (hS v c hSv hNotCore hPar)

end RibTree

/-! ## Part 2: Ring-Buffer Cycle Flush Invariant -/

section CycleFlush

private theorem list_take_self {α : Type} : ∀ (xs : List α), xs.take xs.length = xs
  | [] => rfl
  | a :: xs => by
    show a :: xs.take xs.length = a :: xs
    rw [list_take_self xs]

private theorem list_length_take_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by simp at h
  | n + 1, _ :: xs, h => by
    show (xs.take n).length + 1 = n + 1
    rw [list_length_take_le n xs (Nat.le_of_succ_le_succ h)]

private theorem list_take_of_le_length {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.length ≤ n → xs.take n = xs
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: xs, h => by
    show a :: xs.take n = a :: xs
    rw [list_take_of_le_length n xs (Nat.le_of_succ_le_succ h)]

private theorem list_take_take_of_le {α : Type} :
    ∀ (m n : Nat) (xs : List α), m ≤ n → (xs.take n).take m = xs.take m
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | _ + 1, _ + 1, [], _ => rfl
  | m + 1, n + 1, a :: xs, h => by
    show a :: (xs.take n).take m = a :: xs.take m
    rw [list_take_take_of_le m n xs (Nat.le_of_succ_le_succ h)]

private theorem list_take_append_of_le {α : Type} :
    ∀ (n : Nat) (xs ys : List α),
      xs.length ≤ n → (xs ++ ys).take n = xs ++ ys.take (n - xs.length)
  | n, [], ys, _ => by
    show ys.take n = ys.take (n - 0)
    rfl
  | 0, _ :: _, _, h => by simp at h
  | n + 1, a :: xs, ys, h => by
    show a :: (xs ++ ys).take n = a :: (xs ++ ys.take ((n + 1) - (xs.length + 1)))
    have hsub : (n + 1) - (xs.length + 1) = n - xs.length := by omega
    rw [hsub, list_take_append_of_le n xs ys (Nat.le_of_succ_le_succ h)]

private theorem list_mem_of_mem_take {α : Type} :
    ∀ {n : Nat} {xs : List α} {x : α}, x ∈ xs.take n → x ∈ xs
  | 0, _, _, h => by simp [List.take] at h
  | _ + 1, [], _, h => by simp [List.take] at h
  | n + 1, a :: xs, x, h => by
    simp [List.take] at h
    cases h with
    | inl heq => subst heq; simp
    | inr ht => simp [list_mem_of_mem_take ht]

private theorem getElem_mem_list {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs[i]'hi ∈ xs
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp
  | _ :: xs, i + 1, hi => by
    have hih := getElem_mem_list xs i (Nat.lt_of_succ_lt_succ hi)
    simp [hih]

/-- Pairwise distinctness of elements in a list. -/
def NoDup {α : Type} (xs : List α) : Prop :=
  ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), xs[i]'hi = xs[j]'hj → i = j

/-- A non-empty simple cycle of distinct cells. -/
structure SimpleCycle (Cell : Type) where
  cells    : List Cell
  nonempty : 0 < cells.length
  nodup    : NoDup cells

/-- Cell at cyclic index `i` along `C`. -/
def SimpleCycle.cellAt {Cell : Type} (C : SimpleCycle Cell) (i : Nat) : Cell :=
  C.cells[i % C.cells.length]'(Nat.mod_lt i C.nonempty)

theorem SimpleCycle.cellAt_mem {Cell : Type} (C : SimpleCycle Cell) (i : Nat) :
    C.cellAt i ∈ C.cells :=
  getElem_mem_list C.cells (i % C.cells.length) (Nat.mod_lt i C.nonempty)

/-- One non-eating snake step: push `newHead` at the front, drop the tail cell. -/
def stepSnake {Cell : Type} (newHead : Cell) (body : List Cell) : List Cell :=
  (newHead :: body).take body.length

theorem stepSnake_length {Cell : Type} (newHead : Cell) (body : List Cell) :
    (stepSnake newHead body).length = body.length := by
  unfold stepSnake
  exact list_length_take_le body.length (newHead :: body) (Nat.le_succ body.length)

/-- Advance a snake by `k` non-eating steps along head sequence `nextHead 0, nextHead 1, ...`. -/
def advanceSnake {Cell : Type} (nextHead : Nat → Cell) : Nat → List Cell → List Cell
  | 0,     body => body
  | k + 1, body => stepSnake (nextHead k) (advanceSnake nextHead k body)

theorem advanceSnake_length {Cell : Type} (nextHead : Nat → Cell) :
    ∀ (k : Nat) (body : List Cell), (advanceSnake nextHead k body).length = body.length
  | 0,     _    => rfl
  | k + 1, body => by
    show (stepSnake (nextHead k) (advanceSnake nextHead k body)).length = body.length
    rw [stepSnake_length, advanceSnake_length nextHead k body]

/-- Reversed prefix `[f (k-1), f (k-2), ..., f 0]`. -/
def revPrefix {α : Type} (f : Nat → α) : Nat → List α
  | 0     => []
  | k + 1 => f k :: revPrefix f k

theorem revPrefix_length {α : Type} (f : Nat → α) :
    ∀ k, (revPrefix f k).length = k
  | 0     => rfl
  | k + 1 => by
    show (revPrefix f k).length + 1 = k + 1
    rw [revPrefix_length f k]

theorem revPrefix_getElem {α : Type} (f : Nat → α) :
    ∀ (k i : Nat) (hi : i < (revPrefix f k).length),
      (revPrefix f k)[i]'hi = f (k - 1 - i)
  | 0, _, hi => by simp [revPrefix] at hi
  | k + 1, 0, _ => by
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0]
    rfl
  | k + 1, i + 1, hi => by
    have hi' : i < (revPrefix f k).length := Nat.lt_of_succ_lt_succ hi
    have hih := revPrefix_getElem f k i hi'
    have hidx : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    rw [hidx]
    exact hih

private theorem revPrefix_mem_of_all {α : Type} (f : Nat → α) {P : α → Prop}
    (hf : ∀ t, P (f t)) : ∀ (k : Nat) (x : α), x ∈ revPrefix f k → P x
  | 0, _, h => by simp [revPrefix] at h
  | k + 1, x, h => by
    simp [revPrefix] at h
    cases h with
    | inl heq => subst heq; exact hf k
    | inr ht => exact revPrefix_mem_of_all f hf k x ht

/-- Exact ring-buffer formula for `advanceSnake` after any `k` non-eating steps. -/
theorem advanceSnake_eq {Cell : Type} (nextHead : Nat → Cell) (body : List Cell) :
    ∀ k, advanceSnake nextHead k body =
      (revPrefix nextHead k).take body.length ++ body.take (body.length - k)
  | 0 => by
    simp [advanceSnake, revPrefix, list_take_self]
  | k + 1 => by
    show stepSnake (nextHead k) (advanceSnake nextHead k body) = _
    unfold stepSnake
    rw [advanceSnake_length, advanceSnake_eq nextHead body k]
    if hk : k < body.length then
      have htake_rp : (revPrefix nextHead k).take body.length = revPrefix nextHead k :=
        list_take_of_le_length body.length (revPrefix nextHead k) (by rw [revPrefix_length]; omega)
      have htake_rp' : (revPrefix nextHead (k + 1)).take body.length = revPrefix nextHead (k + 1) :=
        list_take_of_le_length body.length (revPrefix nextHead (k + 1)) (by rw [revPrefix_length]; omega)
      rw [htake_rp, htake_rp']
      show (revPrefix nextHead (k + 1) ++ body.take (body.length - k)).take body.length =
        revPrefix nextHead (k + 1) ++ body.take (body.length - (k + 1))
      rw [list_take_append_of_le body.length (revPrefix nextHead (k + 1))
            (body.take (body.length - k)) (by rw [revPrefix_length]; omega)]
      rw [revPrefix_length]
      rw [list_take_take_of_le (body.length - (k + 1)) (body.length - k) body (by omega)]
    else
      have hsub1 : body.length - k = 0 := by omega
      have hsub2 : body.length - (k + 1) = 0 := by omega
      rw [hsub1, hsub2]
      show (nextHead k :: ((revPrefix nextHead k).take body.length ++ [])).take body.length =
        (nextHead k :: revPrefix nextHead k).take body.length ++ []
      rw [List.append_nil, List.append_nil]
      cases body.length with
      | zero => rfl
      | succ m =>
        show nextHead k :: ((revPrefix nextHead k).take (m + 1)).take m =
          nextHead k :: (revPrefix nextHead k).take m
        rw [list_take_take_of_le m (m + 1) (revPrefix nextHead k) (Nat.le_succ m)]

theorem flush_eq_revPrefix {Cell : Type} (nextHead : Nat → Cell) (body : List Cell) :
    advanceSnake nextHead body.length body = revPrefix nextHead body.length := by
  rw [advanceSnake_eq]
  have hsub : body.length - body.length = 0 := by omega
  rw [hsub]
  show (revPrefix nextHead body.length).take body.length ++ [] = revPrefix nextHead body.length
  rw [List.append_nil]
  exact list_take_of_le_length body.length (revPrefix nextHead body.length)
    (by rw [revPrefix_length]; exact Nat.le_refl _)

theorem advanceSnake_eq_take_of_ge {Cell : Type} (nextHead : Nat → Cell) (body : List Cell)
    (k : Nat) (hk : body.length ≤ k) :
    advanceSnake nextHead k body = (revPrefix nextHead k).take body.length := by
  rw [advanceSnake_eq]
  have hsub : body.length - k = 0 := by omega
  rw [hsub]
  show (revPrefix nextHead k).take body.length ++ [] = (revPrefix nextHead k).take body.length
  exact List.append_nil _

/-- After `body.length` non-eating steps along `C`, 100% of the snake's cells lie in `C`. -/
theorem flush_all_in_cycle {Cell : Type} (C : SimpleCycle Cell) (start : Nat) (body : List Cell) :
    ∀ c, c ∈ advanceSnake (fun t => C.cellAt (start + t)) body.length body → c ∈ C.cells := by
  rw [flush_eq_revPrefix]
  intro c hc
  exact revPrefix_mem_of_all (fun t => C.cellAt (start + t))
    (fun t => C.cellAt_mem (start + t)) body.length c hc

/-- Stronger form: holds for any `k ≥ body.length` non-eating steps along `C`. -/
theorem flush_all_in_cycle_ge {Cell : Type} (C : SimpleCycle Cell) (start k : Nat)
    (body : List Cell) (hk : body.length ≤ k) :
    ∀ c, c ∈ advanceSnake (fun t => C.cellAt (start + t)) k body → c ∈ C.cells := by
  rw [advanceSnake_eq_take_of_ge _ _ _ hk]
  intro c hc
  exact revPrefix_mem_of_all (fun t => C.cellAt (start + t))
    (fun t => C.cellAt_mem (start + t)) k c (list_mem_of_mem_take hc)

/--
**Theorem 3 (`flush_vacates_U`)**:
If `C` is disjoint from `U`, then taking `body.length` non-eating steps along `C`
leaves zero cells of the snake in `U`.
-/
theorem flush_vacates_U {Cell : Type} (C : SimpleCycle Cell) (U : BlockSet Cell)
    (hDisj : ∀ c, c ∈ C.cells → ¬ U c) (start : Nat) (body : List Cell) :
    ∀ c, c ∈ advanceSnake (fun t => C.cellAt (start + t)) body.length body → ¬ U c := by
  intro c hc
  exact hDisj c (flush_all_in_cycle C start body c hc)

/-- Variant of Theorem 3 when `C` is disjoint from `U \ core`. -/
theorem flush_vacates_U_diff_core {Cell : Type} (C : SimpleCycle Cell)
    (U core : BlockSet Cell)
    (hDisj : ∀ c, c ∈ C.cells → ¬ SetDiff U core c) (start : Nat) (body : List Cell) :
    ∀ c, c ∈ advanceSnake (fun t => C.cellAt (start + t)) body.length body →
      ¬ SetDiff U core c :=
  flush_vacates_U C (SetDiff U core) hDisj start body

private theorem eq_of_add_mod_eq {s a b L : Nat}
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

theorem revPrefix_cycle_nodup {Cell : Type} (C : SimpleCycle Cell) (start n : Nat)
    (hn : n ≤ C.cells.length) :
    NoDup (revPrefix (fun t => C.cellAt (start + t)) n) := by
  intro i j hi hj heq
  rw [revPrefix_getElem, revPrefix_getElem] at heq
  have hi' : i < n := by rw [revPrefix_length] at hi; exact hi
  have hj' : j < n := by rw [revPrefix_length] at hj; exact hj
  have hmod : (start + (n - 1 - i)) % C.cells.length =
              (start + (n - 1 - j)) % C.cells.length :=
    C.nodup
      ((start + (n - 1 - i)) % C.cells.length)
      ((start + (n - 1 - j)) % C.cells.length)
      (Nat.mod_lt _ C.nonempty)
      (Nat.mod_lt _ C.nonempty)
      heq
  have hsub : n - 1 - i = n - 1 - j :=
    eq_of_add_mod_eq (by omega) (by omega) hmod
  omega

/--
**Theorem 3b (`flush_nodup`)**:
When `body.length < |C|` (even `body.length ≤ |C|`), the flushed snake on `C`
is self-collision-free (`NoDup`).
-/
theorem flush_nodup {Cell : Type} (C : SimpleCycle Cell) (start : Nat) (body : List Cell)
    (hlen : body.length < C.cells.length) :
    NoDup (advanceSnake (fun t => C.cellAt (start + t)) body.length body) := by
  rw [flush_eq_revPrefix]
  exact revPrefix_cycle_nodup C start body.length (Nat.le_of_lt hlen)

end CycleFlush

/-! ## Part 3 (Bonus): 2×2 Block Tour Bijection & Cycle-Merging Theorem -/

section BlockTour

/-- Simple pure-Lean 4 bijection (equivalence) structure. -/
structure Bijection (α β : Type) where
  toFun     : α → β
  invFun    : β → α
  left_inv  : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Iterated function application `f^[n] x`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => f (iter f n x)

theorem iter_add {α : Type} (f : α → α) (m : Nat) :
    ∀ (n : Nat) (x : α), iter f (m + n) x = iter f n (iter f m x)
  | 0,     _ => rfl
  | n + 1, x => by
    show f (iter f (m + n) x) = f (iter f n (iter f m x))
    rw [iter_add f m n x]

private theorem iter_congr {α : Type} {f g : α → α} (h : ∀ x, f x = g x) :
    ∀ n x, iter f n x = iter g n x
  | 0,     _ => rfl
  | n + 1, x => by
    show f (iter f n x) = g (iter g n x)
    rw [iter_congr h n x, h]

/-- The 4 quadrants of a 2×2 block (`0 = NW, 1 = NE, 2 = SE, 3 = SW`). -/
abbrev Quad := Fin 4

/-- Local clockwise turn `q ↦ (q + 1) mod 4`. -/
def qNext (q : Quad) : Quad := ⟨(q.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Local counter-clockwise turn `q ↦ (q + 3) mod 4`. -/
def qPrev (q : Quad) : Quad := ⟨(q.val + 3) % 4, Nat.mod_lt _ (by decide)⟩

/-- Opposite quadrant across a shared block wall `q ↦ (q + 2) mod 4`. -/
def qOpp (q : Quad) : Quad := ⟨(q.val + 2) % 4, Nat.mod_lt _ (by decide)⟩

theorem qPrev_qNext (q : Quad) : qPrev (qNext q) = q := by
  cases q with
  | mk v hv =>
    apply Fin.ext
    show ((v + 1) % 4 + 3) % 4 = v
    omega

theorem qNext_qPrev (q : Quad) : qNext (qPrev q) = q := by
  cases q with
  | mk v hv =>
    apply Fin.ext
    show ((v + 3) % 4 + 1) % 4 = v
    omega

theorem qOpp_qOpp (q : Quad) : qOpp (qOpp q) = q := by
  cases q with
  | mk v hv =>
    apply Fin.ext
    show ((v + 2) % 4 + 2) % 4 = v
    omega

private theorem iter_qNext_val : ∀ (k : Nat) (q : Quad), (iter qNext k q).val = (q.val + k) % 4
  | 0, q => by
    have hlt := q.isLt
    show q.val = (q.val + 0) % 4
    omega
  | k + 1, q => by
    show ((iter qNext k q).val + 1) % 4 = (q.val + (k + 1)) % 4
    rw [iter_qNext_val k q]
    omega

theorem qNext_iter4 (q : Quad) : iter qNext 4 q = q := by
  apply Fin.ext
  rw [iter_qNext_val]
  have hlt := q.isLt
  omega

theorem qNext_ne_self_lt4 (q : Quad) (k : Nat) (hk0 : 0 < k) (hk4 : k < 4) :
    iter qNext k q ≠ q := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [iter_qNext_val] at hval
  have hlt := q.isLt
  omega

/-- A cell in the 2×2 subdivision of block set `B`. -/
abbrev BlockCell (B : Type) := B × Quad

/-- Local 4-cycle step inside each 2×2 block. -/
def localTurn {B : Type} (c : BlockCell B) : BlockCell B := (c.1, qNext c.2)

/-- Inverse local step inside each 2×2 block. -/
def localTurnInv {B : Type} (c : BlockCell B) : BlockCell B := (c.1, qPrev c.2)

theorem localTurnInv_localTurn {B : Type} (c : BlockCell B) :
    localTurnInv (localTurn c) = c := by
  cases c with
  | mk b q =>
    show (b, qPrev (qNext q)) = (b, q)
    rw [qPrev_qNext]

theorem localTurn_localTurnInv {B : Type} (c : BlockCell B) :
    localTurn (localTurnInv c) = c := by
  cases c with
  | mk b q =>
    show (b, qNext (qPrev q)) = (b, q)
    rw [qNext_qPrev]

theorem iter_localTurn {B : Type} :
    ∀ (k : Nat) (b : B) (q : Quad), iter localTurn k (b, q) = (b, iter qNext k q)
  | 0, _, _ => rfl
  | k + 1, b, q => by
    show localTurn (iter localTurn k (b, q)) = (b, qNext (iter qNext k q))
    rw [iter_localTurn k b q]
    rfl

/--
A symmetric graph of open walls between 2×2 blocks:
`link b q = some b'` means the wall entering quadrant `q` of `b` is bridged
to the opposite wall (entering `qOpp q`) of `b'`.
-/
structure BlockGraph (B : Type) where
  link      : B → Quad → Option B
  link_symm : ∀ b q b', link b q = some b' → link b' (qOpp q) = some b

/-- Cross-wall swap across all open tree edges in `G`. -/
def crossSwap {B : Type} (G : BlockGraph B) (c : BlockCell B) : BlockCell B :=
  match G.link c.1 c.2 with
  | some b' => (b', qOpp c.2)
  | none    => c

/-- `crossSwap G` is an involution on `BlockCell B`. -/
theorem crossSwap_involutive {B : Type} (G : BlockGraph B) (c : BlockCell B) :
    crossSwap G (crossSwap G c) = c := by
  cases c with
  | mk b q =>
    unfold crossSwap
    cases h : G.link b q with
    | none =>
      simp [h]
    | some b' =>
      have hback := G.link_symm b q b' h
      simp [hback, qOpp_qOpp]

/-- The 2×2 block-tour successor map: turn locally, then cross any open wall. -/
def nextCell {B : Type} (G : BlockGraph B) (c : BlockCell B) : BlockCell B :=
  crossSwap G (localTurn c)

/-- The 2×2 block-tour predecessor map. -/
def prevCell {B : Type} (G : BlockGraph B) (c : BlockCell B) : BlockCell B :=
  localTurnInv (crossSwap G c)

theorem prevCell_nextCell {B : Type} (G : BlockGraph B) (c : BlockCell B) :
    prevCell G (nextCell G c) = c := by
  unfold prevCell nextCell
  rw [crossSwap_involutive, localTurnInv_localTurn]

theorem nextCell_prevCell {B : Type} (G : BlockGraph B) (c : BlockCell B) :
    nextCell G (prevCell G c) = c := by
  unfold nextCell prevCell
  rw [localTurn_localTurnInv, crossSwap_involutive]

/--
**Bonus Theorem A (`nextCellBijection`)**:
For any symmetric `BlockGraph G`, `nextCell G` is a bijection `BlockCell B ≃ BlockCell B`.
Hence every cell has out-degree 1 and in-degree 1, decomposing the grid into a
disjoint union of simple directed cycles.
-/
def nextCellBijection {B : Type} (G : BlockGraph B) :
    Bijection (BlockCell B) (BlockCell B) where
  toFun     := nextCell G
  invFun    := prevCell G
  left_inv  := prevCell_nextCell G
  right_inv := nextCell_prevCell G

theorem nextCell_injective {B : Type} (G : BlockGraph B) {c₁ c₂ : BlockCell B}
    (h : nextCell G c₁ = nextCell G c₂) : c₁ = c₂ := by
  have h' := congrArg (prevCell G) h
  rw [prevCell_nextCell, prevCell_nextCell] at h'
  exact h'

theorem nextCell_unique_predecessor {B : Type} (G : BlockGraph B) (c : BlockCell B) :
    ∃ p, nextCell G p = c ∧ ∀ p', nextCell G p' = c → p' = p := by
  refine ⟨prevCell G c, nextCell_prevCell G c, ?_⟩
  intro p' hp'
  exact nextCell_injective G (hp'.trans (nextCell_prevCell G c).symm)

/-! ### Cycle-Merging Theorem (Edge Splice Lemma) -/

/-- Transposition swapping `a` and `b` and fixing all other elements. -/
def swap {α : Type} [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

theorem swap_left {α : Type} [DecidableEq α] (a b : α) : swap a b a = b := by
  simp [swap]

theorem swap_right {α : Type} [DecidableEq α] (a b : α) : swap a b b = a := by
  unfold swap
  if hba : b = a then
    simp [hba]
  else
    simp [hba]

theorem swap_other {α : Type} [DecidableEq α] {a b x : α}
    (ha : x ≠ a) (hb : x ≠ b) : swap a b x = x := by
  simp [swap, ha, hb]

theorem swap_comm {α : Type} [DecidableEq α] (a b x : α) : swap a b x = swap b a x := by
  if hxa : x = a then
    rw [hxa, swap_left, swap_right]
  else if hxb : x = b then
    rw [hxb, swap_right, swap_left]
  else
    rw [swap_other hxa hxb, swap_other hxb hxa]

theorem swap_involutive {α : Type} [DecidableEq α] (a b x : α) :
    swap a b (swap a b x) = x := by
  if hxa : x = a then
    rw [hxa, swap_left, swap_right]
  else if hxb : x = b then
    rw [hxb, swap_right, swap_left]
  else
    rw [swap_other hxa hxb, swap_other hxa hxb]

/-- `IsCycle f x L` means `x` lies on a simple cycle of exact period `L > 0` under `f`. -/
structure IsCycle {α : Type} (f : α → α) (x : α) (L : Nat) : Prop where
  pos   : 0 < L
  per   : iter f L x = x
  minim : ∀ k, 0 < k → k < L → iter f k x ≠ x

/-- Two cycles starting at `x` (length `Lx`) and `y` (length `Ly`) are vertex-disjoint. -/
structure DisjointOrbits {α : Type} (f : α → α) (x y : α) (Lx Ly : Nat) : Prop where
  x_avoids_y : ∀ k, k < Lx → iter f k x ≠ y
  y_avoids_x : ∀ k, k < Ly → iter f k y ≠ x

/-- Every isolated 2×2 block is a simple 4-cycle under `localTurn`. -/
theorem localTurn_isCycle {B : Type} (b : B) (q : Quad) :
    IsCycle (localTurn (B := B)) (b, q) 4 where
  pos   := by decide
  per   := by rw [iter_localTurn, qNext_iter4]
  minim := fun k hk0 hk4 heq => by
    rw [iter_localTurn] at heq
    exact qNext_ne_self_lt4 q k hk0 hk4 (congrArg Prod.snd heq)

/-- Distinct isolated 2×2 blocks have disjoint 4-cycles under `localTurn`. -/
theorem localTurn_disjointOrbits {B : Type} {b₁ b₂ : B} (hne : b₁ ≠ b₂) (q₁ q₂ : Quad) :
    DisjointOrbits (localTurn (B := B)) (b₁, q₁) (b₂, q₂) 4 4 where
  x_avoids_y := fun k _ heq => by
    rw [iter_localTurn] at heq
    exact hne (congrArg Prod.fst heq)
  y_avoids_x := fun k _ heq => by
    rw [iter_localTurn] at heq
    exact hne.symm (congrArg Prod.fst heq)

private theorem iter_splice_lt {α : Type} [DecidableEq α]
    (f : α → α) (a b : α) (L : Nat)
    (hmin : ∀ k, 0 < k → k < L → iter f k a ≠ a)
    (hdisj : ∀ k, k < L → iter f k a ≠ b) :
    ∀ k, k < L → iter (fun x => swap a b (f x)) k a = iter f k a
  | 0, _ => rfl
  | k + 1, hk => by
    show swap a b (f (iter (fun x => swap a b (f x)) k a)) = f (iter f k a)
    rw [iter_splice_lt f a b L hmin hdisj k (Nat.lt_of_succ_lt hk)]
    exact swap_other (hmin (k + 1) (Nat.succ_pos k) hk) (hdisj (k + 1) hk)

private theorem iter_splice_switch {α : Type} [DecidableEq α]
    (f : α → α) (a b : α) :
    ∀ (L : Nat), IsCycle f a L → (∀ k, k < L → iter f k a ≠ b) →
      iter (fun x => swap a b (f x)) L a = b
  | 0, hc, _ => absurd hc.pos (Nat.not_lt_zero 0)
  | m + 1, hc, hdisj => by
    show swap a b (f (iter (fun x => swap a b (f x)) m a)) = b
    rw [iter_splice_lt f a b (m + 1) hc.minim hdisj m (Nat.lt_succ_self m)]
    have hper : f (iter f m a) = a := hc.per
    rw [hper]
    exact swap_left a b

/--
**Bonus Theorem B (`splice_merges_disjoint_cycles`)**:
Composing a bijection `f` with a bridge transposition `swap a b` between two
disjoint cycles of lengths `La` and `Lb` merges them into a single simple cycle
of exact length `La + Lb` visiting the exact union of both cycles.
-/
theorem splice_merges_disjoint_cycles {α : Type} [DecidableEq α]
    (f : α → α) (a b : α) (La Lb : Nat)
    (ha : IsCycle f a La) (hb : IsCycle f b Lb)
    (hdisj : DisjointOrbits f a b La Lb) :
    IsCycle (fun x => swap a b (f x)) a (La + Lb) ∧
    (∀ k, k < La → iter (fun x => swap a b (f x)) k a = iter f k a) ∧
    (∀ k, k < Lb → iter (fun x => swap a b (f x)) (La + k) a = iter f k b) := by
  let f' : α → α := fun x => swap a b (f x)
  have hba : ∀ x, f' x = swap b a (f x) := fun x => swap_comm a b (f x)
  have h1 : ∀ k, k < La → iter f' k a = iter f k a :=
    iter_splice_lt f a b La ha.minim hdisj.x_avoids_y
  have hswitch_ab : iter f' La a = b :=
    iter_splice_switch f a b La ha hdisj.x_avoids_y
  have hswitch_ba : iter f' Lb b = a := by
    rw [iter_congr hba Lb b]
    exact iter_splice_switch f b a Lb hb hdisj.y_avoids_x
  have h2 : ∀ k, k < Lb → iter f' (La + k) a = iter f k b := by
    intro k hk
    rw [iter_add f' La k a, hswitch_ab, iter_congr hba k b]
    exact iter_splice_lt f b a Lb hb.minim hdisj.y_avoids_x k hk
  refine ⟨?_, h1, h2⟩
  refine { pos := Nat.add_pos_left ha.pos Lb, per := ?_, minim := ?_ }
  · rw [iter_add f' La Lb a, hswitch_ab, hswitch_ba]
  · intro k hk0 hklt
    if hk1 : k < La then
      rw [h1 k hk1]
      exact ha.minim k hk0 hk1
    else if hk2 : k = La then
      rw [hk2, hswitch_ab]
      exact hdisj.y_avoids_x 0 hb.pos
    else
      have hjlt : k - La < Lb := by omega
      have hkeq : k = La + (k - La) := by omega
      rw [hkeq, h2 (k - La) hjlt]
      exact hdisj.y_avoids_x (k - La) hjlt

/--
**Inductive Tree-Tour Step (`attach_block_merges_cycle`)**:
Attaching a fresh 2×2 block (a 4-cycle) to an existing single cycle of length `4 * n`
via one bridge transposition yields a single Hamiltonian cycle of length `4 * (n + 1)`.
-/
theorem attach_block_merges_cycle {α : Type} [DecidableEq α]
    (f : α → α) (a b : α) (n : Nat)
    (htree : IsCycle f a (4 * n)) (hleaf : IsCycle f b 4)
    (hdisj : DisjointOrbits f a b (4 * n) 4) :
    IsCycle (fun x => swap a b (f x)) a (4 * (n + 1)) := by
  have hmul : 4 * (n + 1) = 4 * n + 4 := by omega
  rw [hmul]
  exact (splice_merges_disjoint_cycles f a b (4 * n) 4 htree hleaf hdisj).1

end BlockTour

end SnakeProof
