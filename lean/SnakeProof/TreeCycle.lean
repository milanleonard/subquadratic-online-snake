import SnakeProof.Basic

/-!
# SnakeProof.TreeCycle

Pure-Lean 4 (zero Mathlib) formalization of:
1. **Orbit Shifting & `SimpleCycle` Bridge (`IsCycle.shift`, `IsCycle.toSimpleCycle`)**:
   - Any point on an `IsCycle f x L` orbit is itself an `IsCycle` of period `L` visiting
     the exact same set of `L` elements.
   - Every `IsCycle f x L` canonically constructs a `SimpleCycle` of length `L` whose
     `cellAt t` equals `iter f t x` for all `t : Nat`.
2. **`BlockGraph` Composition (`emptyBlockGraph`, `addEdge`, `unionBlockGraph`)**:
   - Adding a symmetric bridge wall `(u, q) ↔ (v, qOpp q)` to `G` transforms `nextCell G`
     by exact transposition composition `fun c => swap (u, q) (v, qOpp q) (nextCell G c)`.
   - Unioning two `BlockGraph`s supported on disjoint block sets preserves `nextCell`
     on each component.
3. **Inductive & Rooted-Tree `4 * k` Hamiltonian Cycle Theorems**:
   - `InductiveBlockTree.induces_isCycle`: By induction on tree size (adding one leaf
     2×2 block at a time via `attach_block_merges_cycle`), ANY finite tree of `k ≥ 1`
     2×2 blocks induces a single Hamiltonian `IsCycle` of exact length `4 * k` visiting
     all `4 * k` cells `{c : BlockCell B | c.1 ∈ blocks}`.
   - `ParentTreeSpec.toInductiveBlockTree` & `ParentTreeSpec.induces_isCycle`:
     By maximum-depth leaf-peeling induction, ANY finite rooted parent-pointer tree of
     `k ≥ 1` blocks induces a single Hamiltonian `IsCycle` of length `4 * k`.
4. **Raid-Detour Excursion Splicing Lemma (`raid_detour_splicing`)**:
   - Attaching a disjoint raid tree `S` of `|S|` blocks via one bridge edge `(u, q)`
     to an existing cycle `C` of length `L_C` produces a single simple cycle of length
     `L_C + 4 * |S|` whose excursion from `c_launch = (u, qPrev q)` enters `S` on step `1`,
     visits all `4 * |S|` cells of `S` during steps `1 .. 4 * |S|`, and returns after
     `4 * |S| + 1` steps to the exact next cell `(u, q) = nextCell G_C c_launch` on `C`.
-/

namespace SnakeProof

/-! ## Section 1: Orbit Periodicity, Cyclic Shifting, and `SimpleCycle` Bridge -/

theorem iter_succ_right {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), iter f n (f x) = f (iter f n x)
  | 0,     _ => rfl
  | n + 1, x => by
    show f (iter f n (f x)) = f (f (iter f n x))
    rw [iter_succ_right f n x]

theorem iter_congr_fun {α : Type} {f g : α → α} (h : ∀ x, f x = g x) :
    ∀ (n : Nat) (x : α), iter f n x = iter g n x
  | 0,     _ => rfl
  | n + 1, x => by
    show f (iter f n x) = g (iter g n x)
    rw [iter_congr_fun h n x, h]

theorem iter_congr_on_orbit {α : Type} {f g : α → α} {P : α → Prop}
    (hfg : ∀ y, P y → f y = g y)
    (hclosed : ∀ y, P y → P (f y)) :
    ∀ (n : Nat) {x : α}, P x → iter f n x = iter g n x
  | 0,     _, _  => rfl
  | n + 1, x, hx => by
    have hiterP : P (iter f n x) := by
      clear hfg
      induction n with
      | zero => exact hx
      | succ m ihm => exact hclosed _ ihm
    show f (iter f n x) = g (iter g n x)
    rw [← iter_congr_on_orbit hfg hclosed n hx, hfg _ hiterP]

theorem iter_period_mul {α : Type} {f : α → α} {x : α} {L : Nat}
    (hper : iter f L x = x) : ∀ q : Nat, iter f (L * q) x = x
  | 0     => rfl
  | q + 1 => by
    rw [Nat.mul_succ, iter_add, iter_period_mul hper q, hper]

theorem iter_mod_period {α : Type} {f : α → α} {x : α} {L : Nat}
    (_hpos : 0 < L) (hper : iter f L x = x) (n : Nat) :
    iter f n x = iter f (n % L) x := by
  have hdiv : L * (n / L) + n % L = n := Nat.div_add_mod n L
  conv => lhs; rw [← hdiv]
  rw [iter_add, iter_period_mul hper (n / L)]

/-- Shifting the basepoint of an `IsCycle` by any `d` steps preserves `IsCycle`. -/
theorem IsCycle.shift {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) (d : Nat) : IsCycle f (iter f d x) L := by
  rw [iter_mod_period hc.pos hc.per d]
  have hd : d % L < L := Nat.mod_lt d hc.pos
  refine { pos := hc.pos, per := ?_, minim := ?_ }
  · rw [← iter_add, Nat.add_comm, iter_add, hc.per]
  · intro k hk0 hkL heq
    have hback := congrArg (iter f (L - d % L)) heq
    rw [← iter_add, ← iter_add, ← iter_add] at hback
    have h1 : d % L + (k + (L - d % L)) = L + k := by omega
    have h2 : d % L + (L - d % L) = L := by omega
    rw [h1, h2, iter_add f L k x, hc.per] at hback
    exact hc.minim k hk0 hkL hback

/-- Shifting the basepoint of an `IsCycle` leaves the set of visited elements unchanged. -/
theorem IsCycle.orbit_iff_shift {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) (d : Nat) (z : α) :
    (∃ k, k < L ∧ iter f k (iter f d x) = z) ↔ (∃ k, k < L ∧ iter f k x = z) := by
  rw [iter_mod_period hc.pos hc.per d]
  have hd : d % L < L := Nat.mod_lt d hc.pos
  constructor
  · rintro ⟨k, hkL, rfl⟩
    refine ⟨(d % L + k) % L, Nat.mod_lt _ hc.pos, ?_⟩
    rw [← iter_add, iter_mod_period hc.pos hc.per (d % L + k)]
  · rintro ⟨k, hkL, rfl⟩
    refine ⟨(k + (L - d % L)) % L, Nat.mod_lt _ hc.pos, ?_⟩
    rw [← iter_mod_period (hc.shift (d % L)).pos (hc.shift (d % L)).per, ← iter_add]
    have hsum : d % L + (k + (L - d % L)) = L + k := by omega
    rw [hsum, iter_add f L k x, hc.per]

theorem IsCycle.congr {α : Type} {f g : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) (heq : ∀ n, iter f n x = iter g n x) :
    IsCycle g x L where
  pos   := hc.pos
  per   := by rw [← heq L]; exact hc.per
  minim := fun k hk0 hkL => by rw [← heq k]; exact hc.minim k hk0 hkL

/-- List of `n` consecutive orbit elements `[x, f x, f (f x), ...]`. -/
def orbitFrom {α : Type} (f : α → α) : Nat → α → List α
  | 0,     _ => []
  | n + 1, x => x :: orbitFrom f n (f x)

theorem orbitFrom_length {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), (orbitFrom f n x).length = n
  | 0,     _ => rfl
  | n + 1, x => by
    show (orbitFrom f n (f x)).length + 1 = n + 1
    rw [orbitFrom_length f n (f x)]

theorem orbitFrom_getElem {α : Type} (f : α → α) :
    ∀ (n i : Nat) (x : α) (hi : i < (orbitFrom f n x).length),
      (orbitFrom f n x)[i]'hi = iter f i x
  | 0,     _, _, hi => by simp [orbitFrom] at hi
  | _ + 1, 0, _, _  => rfl
  | n + 1, i + 1, x, hi => by
    have hi' : i < (orbitFrom f n (f x)).length := Nat.lt_of_succ_lt_succ hi
    show (orbitFrom f n (f x))[i]'hi' = f (iter f i x)
    rw [orbitFrom_getElem f n i (f x) hi', iter_succ_right]

theorem mem_orbitFrom_iff {α : Type} (f : α → α) :
    ∀ (n : Nat) (x y : α), y ∈ orbitFrom f n x ↔ ∃ k, k < n ∧ iter f k x = y
  | 0, _, _ => by
    simp [orbitFrom]
  | n + 1, x, y => by
    simp only [orbitFrom, List.mem_cons]
    rw [mem_orbitFrom_iff f n (f x) y]
    constructor
    · intro h
      cases h with
      | inl hyx => exact ⟨0, Nat.zero_lt_succ n, hyx.symm⟩
      | inr hk =>
        rcases hk with ⟨k, hk, heq⟩
        refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        change f (iter f k x) = y
        rw [← iter_succ_right f k x]
        exact heq
    · rintro ⟨k, hk, heq⟩
      cases k with
      | zero => exact Or.inl heq.symm
      | succ m =>
        apply Or.inr
        refine ⟨m, Nat.lt_of_succ_lt_succ hk, ?_⟩
        rw [iter_succ_right]
        exact heq

theorem IsCycle.orbitFrom_nodup {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) : NoDup (orbitFrom f L x) := by
  intro i j hi hj heq
  rw [orbitFrom_getElem, orbitFrom_getElem] at heq
  rw [orbitFrom_length] at hi hj
  if hlt : i < j then
    have hback := congrArg (iter f (L - j)) heq
    rw [← iter_add, ← iter_add] at hback
    have hjL : j + (L - j) = L := by omega
    rw [hjL, hc.per] at hback
    exact False.elim (hc.minim (i + (L - j)) (by omega) (by omega) hback)
  else if hgt : j < i then
    have hback := congrArg (iter f (L - i)) heq.symm
    rw [← iter_add, ← iter_add] at hback
    have hiL : i + (L - i) = L := by omega
    rw [hiL, hc.per] at hback
    exact False.elim (hc.minim (j + (L - i)) (by omega) (by omega) hback)
  else
    omega

/-- Convert any `IsCycle f x L` into a concrete `SimpleCycle` of length `L`. -/
def IsCycle.toSimpleCycle {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) : SimpleCycle α where
  cells    := orbitFrom f L x
  nonempty := by rw [orbitFrom_length]; exact hc.pos
  nodup    := hc.orbitFrom_nodup

theorem IsCycle.toSimpleCycle_length {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) : hc.toSimpleCycle.cells.length = L :=
  orbitFrom_length f L x

theorem IsCycle.toSimpleCycle_cellAt {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) (t : Nat) : hc.toSimpleCycle.cellAt t = iter f t x := by
  unfold SimpleCycle.cellAt IsCycle.toSimpleCycle
  simp only [orbitFrom_getElem, orbitFrom_length]
  exact (iter_mod_period hc.pos hc.per t).symm

theorem IsCycle.mem_toSimpleCycle_iff {α : Type} {f : α → α} {x : α} {L : Nat}
    (hc : IsCycle f x L) (y : α) :
    y ∈ hc.toSimpleCycle.cells ↔ ∃ k, k < L ∧ iter f k x = y :=
  mem_orbitFrom_iff f L x y

/-! ## Section 2: `BlockGraph` Operations (`emptyBlockGraph`, `addEdge`, `unionBlockGraph`) -/

/-- The edgeless `BlockGraph` where every 2×2 block is an isolated 4-cycle. -/
def emptyBlockGraph (B : Type) : BlockGraph B where
  link      := fun _ _ => none
  link_symm := fun _ _ _ h => nomatch h

theorem nextCell_emptyBlockGraph {B : Type} (c : BlockCell B) :
    nextCell (emptyBlockGraph B) c = localTurn c :=
  rfl

/-- All open walls of `G` have both endpoint blocks inside `S`. -/
def ActiveIn {B : Type} (G : BlockGraph B) (S : BlockSet B) : Prop :=
  ∀ u q v, G.link u q = some v → S u ∧ S v

theorem activeIn_empty (B : Type) (S : BlockSet B) : ActiveIn (emptyBlockGraph B) S :=
  fun _ _ _ h => nomatch h

theorem activeIn_mono {B : Type} {G : BlockGraph B} {S₁ S₂ : BlockSet B}
    (h : ActiveIn G S₁) (hsub : Subset S₁ S₂) : ActiveIn G S₂ :=
  fun u q v hlink =>
    let ⟨hu, hv⟩ := h u q v hlink
    ⟨hsub u hu, hsub v hv⟩

theorem link_none_of_not_active {B : Type} {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) {b : B} (hb : ¬ S b) (q : Quad) :
    G.link b q = none := by
  cases h : G.link b q with
  | none => rfl
  | some b' => exact False.elim (hb (hAct b q b' h).1)

theorem nextCell_outside_active {B : Type} {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) {b : B} (hb : ¬ S b) (q : Quad) :
    nextCell G (b, q) = localTurn (b, q) := by
  unfold nextCell localTurn crossSwap
  simp [link_none_of_not_active hAct hb]

theorem iter_nextCell_outside_active {B : Type} {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) {b : B} (hb : ¬ S b) :
    ∀ (k : Nat) (q : Quad), iter (nextCell G) k (b, q) = iter localTurn k (b, q)
  | 0,     _ => rfl
  | k + 1, q => by
    show nextCell G (iter (nextCell G) k (b, q)) = localTurn (iter localTurn k (b, q))
    rw [iter_nextCell_outside_active hAct hb k q, iter_localTurn, nextCell_outside_active hAct hb]

theorem isCycle_outside_active {B : Type} {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) {b : B} (hb : ¬ S b) (q : Quad) :
    IsCycle (nextCell G) (b, q) 4 :=
  (localTurn_isCycle b q).congr (fun n => (iter_nextCell_outside_active hAct hb n q).symm)

theorem nextCell_preserves_active {B : Type} {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) {c : BlockCell B} (hc : S c.1) :
    S (nextCell G c).1 := by
  cases c with
  | mk b q =>
    unfold nextCell localTurn crossSwap
    cases h : G.link b (qNext q) with
    | none => exact hc
    | some b' => exact (hAct b (qNext q) b' h).2

theorem iter_nextCell_preserves_active {B : Type} {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) :
    ∀ (k : Nat) {c : BlockCell B}, S c.1 → S (iter (nextCell G) k c).1
  | 0,     _, hc => hc
  | k + 1, _, hc =>
    nextCell_preserves_active hAct (iter_nextCell_preserves_active hAct k hc)

/-- Add a single symmetric open wall `(u, q) ↔ (v, qOpp q)` to `G`. -/
def addEdge {B : Type} [DecidableEq B] (G : BlockGraph B) (u v : B) (q : Quad)
    (hne : u ≠ v) (hu : G.link u q = none) (hv : G.link v (qOpp q) = none) :
    BlockGraph B where
  link b q' :=
    if b = u ∧ q' = q then some v
    else if b = v ∧ q' = qOpp q then some u
    else G.link b q'
  link_symm b q' b' hlink := by
    dsimp only at hlink ⊢
    if h1 : b = u ∧ q' = q then
      have hvb : v = b' := by simp [h1] at hlink; exact hlink
      rw [← hvb, h1.1, h1.2]
      have hvu : ¬ (v = u ∧ qOpp q = q) := fun ⟨heq, _⟩ => hne heq.symm
      simp [hvu]
    else if h2 : b = v ∧ q' = qOpp q then
      rw [if_neg h1, if_pos h2] at hlink
      injection hlink with hub
      rw [← hub, h2.1, h2.2]
      simp [qOpp_qOpp]
    else
      simp only [h1, h2, ↓reduceIte] at hlink
      have hback := G.link_symm b q' b' hlink
      have hn1 : ¬ (b' = u ∧ qOpp q' = q) := by
        rintro ⟨hb'u, hq⟩
        rw [hb'u, hq, hu] at hback
        cases hback
      have hn2 : ¬ (b' = v ∧ qOpp q' = qOpp q) := by
        rintro ⟨hb'v, hq⟩
        rw [hb'v, hq, hv] at hback
        cases hback
      simp [hn1, hn2, hback]

theorem crossSwap_addEdge {B : Type} [DecidableEq B] (G : BlockGraph B) (u v : B) (q : Quad)
    (hne : u ≠ v) (hu : G.link u q = none) (hv : G.link v (qOpp q) = none)
    (c : BlockCell B) :
    crossSwap (addEdge G u v q hne hu hv) c = swap (u, q) (v, qOpp q) (crossSwap G c) := by
  cases c with
  | mk b q' =>
    if h1 : b = u ∧ q' = q then
      rcases h1 with ⟨rfl, rfl⟩
      have hcs : crossSwap G (b, q') = (b, q') := by simp [crossSwap, hu]
      rw [hcs, swap_left]
      simp [crossSwap, addEdge]
    else if h2 : b = v ∧ q' = qOpp q then
      rcases h2 with ⟨rfl, rfl⟩
      have hcs : crossSwap G (b, qOpp q) = (b, qOpp q) := by simp [crossSwap, hv]
      rw [hcs, swap_right]
      simp [crossSwap, addEdge, h1, qOpp_qOpp]
    else
      have hcs_eq : crossSwap (addEdge G u v q hne hu hv) (b, q') = crossSwap G (b, q') := by
        simp [crossSwap, addEdge, h1, h2]
      rw [hcs_eq]
      have hna : crossSwap G (b, q') ≠ (u, q) := by
        intro heq
        have hinv := congrArg (crossSwap G) heq
        rw [crossSwap_involutive] at hinv
        have hcsa : crossSwap G (u, q) = (u, q) := by simp [crossSwap, hu]
        rw [hcsa] at hinv
        exact h1 ⟨congrArg Prod.fst hinv, congrArg Prod.snd hinv⟩
      have hnb : crossSwap G (b, q') ≠ (v, qOpp q) := by
        intro heq
        have hinv := congrArg (crossSwap G) heq
        rw [crossSwap_involutive] at hinv
        have hcsb : crossSwap G (v, qOpp q) = (v, qOpp q) := by simp [crossSwap, hv]
        rw [hcsb] at hinv
        exact h2 ⟨congrArg Prod.fst hinv, congrArg Prod.snd hinv⟩
      exact (swap_other hna hnb).symm

/--
Key bridge identity: adding wall `(u, q) ↔ (v, qOpp q)` transforms `nextCell G`
by exact post-composition with `swap (u, q) (v, qOpp q)`.
-/
theorem nextCell_addEdge {B : Type} [DecidableEq B] (G : BlockGraph B) (u v : B) (q : Quad)
    (hne : u ≠ v) (hu : G.link u q = none) (hv : G.link v (qOpp q) = none)
    (c : BlockCell B) :
    nextCell (addEdge G u v q hne hu hv) c = swap (u, q) (v, qOpp q) (nextCell G c) :=
  crossSwap_addEdge G u v q hne hu hv (localTurn c)

theorem activeIn_addEdge {B : Type} [DecidableEq B] {G : BlockGraph B} {S : BlockSet B}
    (hAct : ActiveIn G S) {u v : B} {q : Quad}
    (hne : u ≠ v) (hu : G.link u q = none) (hv : G.link v (qOpp q) = none)
    (huS : S u) (hvS : S v) :
    ActiveIn (addEdge G u v q hne hu hv) S := by
  intro b q' b' hlink
  unfold addEdge at hlink
  if h1 : b = u ∧ q' = q then
    rcases h1 with ⟨rfl, rfl⟩
    simp only [true_and, ↓reduceIte, Option.some.injEq] at hlink
    subst hlink
    exact ⟨huS, hvS⟩
  else if h2 : b = v ∧ q' = qOpp q then
    rcases h2 with ⟨rfl, rfl⟩
    simp only [h1, ↓reduceIte, true_and, Option.some.injEq] at hlink
    subst hlink
    exact ⟨hvS, huS⟩
  else
    simp only [h1, h2, ↓reduceIte] at hlink
    exact hAct b q' b' hlink

/-- Disjoint union of two `BlockGraph`s supported on disjoint block sets `S₁` and `S₂`. -/
def unionBlockGraph {B : Type} (G₁ G₂ : BlockGraph B)
    (S₁ S₂ : BlockSet B) (h₁ : ActiveIn G₁ S₁) (h₂ : ActiveIn G₂ S₂)
    (hdisj : Disjoint S₁ S₂) : BlockGraph B where
  link b q :=
    match G₁.link b q with
    | some b' => some b'
    | none    => G₂.link b q
  link_symm b q b' hlink := by
    dsimp only at hlink ⊢
    cases hg1 : G₁.link b q with
    | some w =>
      rw [hg1] at hlink
      injection hlink with hw
      subst hw
      rw [G₁.link_symm b q w hg1]
    | none =>
      rw [hg1] at hlink
      have hb'S₂ : S₂ b' := (h₂ b q b' hlink).2
      have hb'NotS₁ : ¬ S₁ b' := fun hb'S₁ => hdisj b' hb'S₁ hb'S₂
      rw [link_none_of_not_active h₁ hb'NotS₁ (qOpp q)]
      exact G₂.link_symm b q b' hlink

theorem activeIn_unionBlockGraph {B : Type} {G₁ G₂ : BlockGraph B}
    {S₁ S₂ : BlockSet B} (h₁ : ActiveIn G₁ S₁) (h₂ : ActiveIn G₂ S₂)
    (hdisj : Disjoint S₁ S₂) :
    ActiveIn (unionBlockGraph G₁ G₂ S₁ S₂ h₁ h₂ hdisj) (SetUnion S₁ S₂) := by
  intro b q b' hlink
  dsimp only [unionBlockGraph] at hlink
  cases hg1 : G₁.link b q with
  | some w =>
    rw [hg1] at hlink
    injection hlink with hw
    subst hw
    have ⟨hb, hw⟩ := h₁ b q w hg1
    exact ⟨Or.inl hb, Or.inl hw⟩
  | none =>
    rw [hg1] at hlink
    have ⟨hb, hb'⟩ := h₂ b q b' hlink
    exact ⟨Or.inr hb, Or.inr hb'⟩

theorem nextCell_union_left {B : Type} {G₁ G₂ : BlockGraph B}
    {S₁ S₂ : BlockSet B} (h₁ : ActiveIn G₁ S₁) (h₂ : ActiveIn G₂ S₂)
    (hdisj : Disjoint S₁ S₂) {c : BlockCell B} (hc : S₁ c.1) :
    nextCell (unionBlockGraph G₁ G₂ S₁ S₂ h₁ h₂ hdisj) c = nextCell G₁ c := by
  cases c with
  | mk b q =>
    unfold nextCell localTurn crossSwap unionBlockGraph
    cases hg1 : G₁.link b (qNext q) with
    | some b' => simp [hg1]
    | none =>
      have hnotS₂ : ¬ S₂ b := hdisj b hc
      simp [hg1, link_none_of_not_active h₂ hnotS₂ (qNext q)]

theorem nextCell_union_right {B : Type} {G₁ G₂ : BlockGraph B}
    {S₁ S₂ : BlockSet B} (h₁ : ActiveIn G₁ S₁) (h₂ : ActiveIn G₂ S₂)
    (hdisj : Disjoint S₁ S₂) {c : BlockCell B} (hc : S₂ c.1) :
    nextCell (unionBlockGraph G₁ G₂ S₁ S₂ h₁ h₂ hdisj) c = nextCell G₂ c := by
  cases c with
  | mk b q =>
    unfold nextCell localTurn crossSwap unionBlockGraph
    have hnotS₁ : ¬ S₁ b := fun hb1 => hdisj b hb1 hc
    simp [link_none_of_not_active h₁ hnotS₁ (qNext q)]

/-! ## Section 3: Inductive Block Trees & Hamiltonian `4 * k` Cycle Theorem -/

/-- Structural list pairwise-distinctness predicate. -/
inductive ListNodup {α : Type} : List α → Prop where
  | nil  : ListNodup []
  | cons {x : α} {xs : List α} (hx : x ∉ xs) (hxs : ListNodup xs) : ListNodup (x :: xs)

theorem ListNodup.toNoDup {α : Type} : ∀ {xs : List α}, ListNodup xs → NoDup xs
  | [], _ => fun _ _ hi _ _ => nomatch hi
  | x :: xs, ListNodup.cons hx hxs => by
    intro i j hi hj heq
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        have hmem : xs[j']'hj' ∈ xs := by
          clear hx hxs hi hj heq
          induction xs generalizing j' with
          | nil => nomatch hj'
          | cons a as ihas =>
            cases j' with
            | zero => exact List.Mem.head as
            | succ m => exact List.Mem.tail a (ihas m (Nat.lt_of_succ_lt_succ hj'))
        change x = xs[j']'hj' at heq
        rw [← heq] at hmem
        exact False.elim (hx hmem)
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hmem : xs[i']'hi' ∈ xs := by
          clear hx hxs hi hj heq
          induction xs generalizing i' with
          | nil => nomatch hi'
          | cons a as ihas =>
            cases i' with
            | zero => exact List.Mem.head as
            | succ m => exact List.Mem.tail a (ihas m (Nat.lt_of_succ_lt_succ hi'))
        change xs[i']'hi' = x at heq
        rw [heq] at hmem
        exact False.elim (hx hmem)
      | succ j' =>
        exact congrArg Nat.succ
          (hxs.toNoDup i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/--
`InductiveBlockTree bs G` witnesses that `(bs, G)` is a finite tree of `bs.length ≥ 1`
2×2 blocks constructed by starting from a single root block and repeatedly attaching
fresh leaf blocks across unused boundary walls.
-/
inductive InductiveBlockTree {B : Type} [DecidableEq B] : List B → BlockGraph B → Prop where
  | single (r : B) : InductiveBlockTree [r] (emptyBlockGraph B)
  | attachLeaf {bs : List B} {G : BlockGraph B}
      (hT : InductiveBlockTree bs G)
      (u v : B) (q : Quad)
      (hu_mem : u ∈ bs)
      (hv_fresh : v ∉ bs)
      (hne : u ≠ v)
      (hu_free : G.link u q = none)
      (hv_free : G.link v (qOpp q) = none) :
      InductiveBlockTree (v :: bs) (addEdge G u v q hne hu_free hv_free)

namespace InductiveBlockTree

theorem pos_length {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) : 0 < bs.length := by
  cases hT with
  | single _ => exact Nat.zero_lt_succ 0
  | attachLeaf _ _ _ _ _ _ _ _ _ => exact Nat.zero_lt_succ _

theorem nodup {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) : ListNodup bs := by
  induction hT with
  | single r => exact ListNodup.cons (fun h => nomatch h) ListNodup.nil
  | attachLeaf _ _ _ _ _ hv_fresh _ _ _ ih => exact ListNodup.cons hv_fresh ih

theorem activeIn {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) : ActiveIn G (fun b => b ∈ bs) := by
  induction hT with
  | single r => exact activeIn_empty B _
  | attachLeaf _ u v q hu_mem _ hne hu_free hv_free ih =>
    apply activeIn_addEdge (activeIn_mono ih (fun x hx => List.Mem.tail v hx)) hne hu_free hv_free
    · exact List.Mem.tail v hu_mem
    · exact List.Mem.head _

/-- Smart constructor deriving `u ≠ v` and `G.link v (qOpp q) = none` automatically. -/
theorem addLeaf {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) (u v : B) (q : Quad)
    (hu_mem : u ∈ bs) (hv_fresh : v ∉ bs) (hu_free : G.link u q = none) :
    have hne : u ≠ v := fun heq => hv_fresh (heq ▸ hu_mem)
    have hv_free : G.link v (qOpp q) = none := link_none_of_not_active hT.activeIn hv_fresh (qOpp q)
    InductiveBlockTree (v :: bs) (addEdge G u v q hne hu_free hv_free) :=
  attachLeaf hT u v q hu_mem hv_fresh
    (fun heq => hv_fresh (heq ▸ hu_mem))
    hu_free
    (link_none_of_not_active hT.activeIn hv_fresh (qOpp q))

private theorem localTurn_orbit_mem {B : Type} (b : B) (q : Quad) (c : BlockCell B) :
    (∃ k, k < 4 ∧ iter localTurn k (b, q) = c) ↔ c.1 = b := by
  constructor
  · rintro ⟨k, _, rfl⟩
    rw [iter_localTurn]
  · intro hb
    cases c with
    | mk b' q' =>
      change b' = b at hb
      subst hb
      refine ⟨(q'.val + 4 - q.val) % 4, Nat.mod_lt _ (by decide), ?_⟩
      rw [iter_localTurn]
      refine Prod.ext rfl ?_
      apply Fin.ext
      have hq := q.isLt
      have hq' := q'.isLt
      have hiter : ∀ m (q₀ : Quad), (iter qNext m q₀).val = (q₀.val + m) % 4 := by
        intro m
        induction m with
        | zero =>
          intro q₀
          have hlt := q₀.isLt
          show q₀.val = (q₀.val + 0) % 4
          omega
        | succ m ihm =>
          intro q₀
          show ((iter qNext m q₀).val + 1) % 4 = (q₀.val + (m + 1)) % 4
          rw [ihm q₀]
          omega
      rw [hiter]
      dsimp only
      omega

/--
**Main Inductive Tree-Cycle Theorem (`InductiveBlockTree.induces_isCycle`)**:
By induction on tree size using `attach_block_merges_cycle`, ANY finite tree of
`k = bs.length ≥ 1` 2×2 blocks induces a SINGLE Hamiltonian `IsCycle` of exact
length `4 * k` visiting the exact `4 * k` cells `{c : BlockCell B | c.1 ∈ bs}`!
-/
theorem induces_isCycle {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) :
    ∀ b, b ∈ bs → ∀ q : Quad,
      IsCycle (nextCell G) (b, q) (4 * bs.length) ∧
      ∀ c : BlockCell B,
        (∃ k, k < 4 * bs.length ∧ iter (nextCell G) k (b, q) = c) ↔ c.1 ∈ bs := by
  induction hT with
  | single r =>
    intro b hb q
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨localTurn_isCycle b q, ?_⟩
    intro c
    simp only [List.length_singleton, Nat.mul_one, List.mem_singleton]
    exact localTurn_orbit_mem b q c
  | @attachLeaf bs G hT u v q hu_mem hv_fresh hne hu_free hv_free ih =>
    have hActG : ActiveIn G (fun x => x ∈ bs) := hT.activeIn
    obtain ⟨hCycU, hOrbU⟩ := ih u hu_mem q
    let a : BlockCell B := (u, q)
    let bLeaf : BlockCell B := (v, qOpp q)
    let G' := addEdge G u v q hne hu_free hv_free
    have hCycLeaf : IsCycle (nextCell G) bLeaf 4 :=
      isCycle_outside_active hActG hv_fresh (qOpp q)
    have hOrbLeaf : ∀ c : BlockCell B,
        (∃ k, k < 4 ∧ iter (nextCell G) k bLeaf = c) ↔ c.1 = v := by
      intro c
      have hcongr : ∀ k, iter (nextCell G) k bLeaf = iter localTurn k bLeaf :=
        fun k => iter_nextCell_outside_active hActG hv_fresh k (qOpp q)
      simp only [hcongr]
      exact localTurn_orbit_mem v (qOpp q) c
    have hDisj : DisjointOrbits (nextCell G) a bLeaf (4 * bs.length) 4 := by
      refine { x_avoids_y := ?_, y_avoids_x := ?_ }
      · intro k hk heq
        have hmem : bLeaf.1 ∈ bs := (hOrbU bLeaf).mp ⟨k, hk, heq⟩
        exact hv_fresh hmem
      · intro k hk heq
        have heqv : a.1 = v := (hOrbLeaf a).mp ⟨k, hk, heq⟩
        exact hne heqv
    have hNextEq : ∀ x, swap a bLeaf (nextCell G x) = nextCell G' x :=
      fun x => (nextCell_addEdge G u v q hne hu_free hv_free x).symm
    have hCycA_raw : IsCycle (fun x => swap a bLeaf (nextCell G x)) a (4 * (bs.length + 1)) :=
      attach_block_merges_cycle (nextCell G) a bLeaf bs.length hCycU hCycLeaf hDisj
    have hCycA : IsCycle (nextCell G') a (4 * (v :: bs).length) :=
      hCycA_raw.congr (fun n => iter_congr_fun hNextEq n a)
    obtain ⟨_, hSeg1, hSeg2⟩ :=
      splice_merges_disjoint_cycles (nextCell G) a bLeaf (4 * bs.length) 4 hCycU hCycLeaf hDisj
    have hOrbA : ∀ c : BlockCell B,
        (∃ k, k < 4 * (v :: bs).length ∧ iter (nextCell G') k a = c) ↔ c.1 ∈ (v :: bs) := by
      intro c
      have hlen : 4 * (v :: bs).length = 4 * bs.length + 4 := by
        show 4 * (bs.length + 1) = 4 * bs.length + 4
        omega
      rw [hlen]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rw [← iter_congr_fun hNextEq k a]
        if hk1 : k < 4 * bs.length then
          rw [hSeg1 k hk1]
          exact List.Mem.tail v ((hOrbU _).mp ⟨k, hk1, rfl⟩)
        else
          have hj : k - 4 * bs.length < 4 := by omega
          have hkeq : k = 4 * bs.length + (k - 4 * bs.length) := by omega
          rw [hkeq, hSeg2 (k - 4 * bs.length) hj]
          have hv_eq : (iter (nextCell G) (k - 4 * bs.length) bLeaf).1 = v :=
            (hOrbLeaf _).mp ⟨k - 4 * bs.length, hj, rfl⟩
          rw [hv_eq]
          exact List.Mem.head bs
      · intro hc_mem
        simp only [List.mem_cons] at hc_mem
        cases hc_mem with
        | inl hcv =>
          obtain ⟨j, hj4, hj_eq⟩ := (hOrbLeaf c).mpr hcv
          refine ⟨4 * bs.length + j, by omega, ?_⟩
          rw [← iter_congr_fun hNextEq (4 * bs.length + j) a, hSeg2 j hj4]
          exact hj_eq
        | inr hcbs =>
          obtain ⟨k, hk, hk_eq⟩ := (hOrbU c).mpr hcbs
          refine ⟨k, by omega, ?_⟩
          rw [← iter_congr_fun hNextEq k a, hSeg1 k hk]
          exact hk_eq
    intro b hb q'
    obtain ⟨d, hd, hd_eq⟩ := (hOrbA (b, q')).mpr hb
    rw [← hd_eq]
    exact ⟨hCycA.shift d, fun c => (hCycA.orbit_iff_shift d c).trans (hOrbA c)⟩

/-- Direct `SimpleCycle` of length `4 * bs.length` induced by any `InductiveBlockTree`. -/
def toSimpleCycle {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) (b : B) (hb : b ∈ bs) (q : Quad) :
    SimpleCycle (BlockCell B) :=
  (hT.induces_isCycle b hb q).1.toSimpleCycle

theorem toSimpleCycle_length {B : Type} [DecidableEq B] {bs : List B} {G : BlockGraph B}
    (hT : InductiveBlockTree bs G) (b : B) (hb : b ∈ bs) (q : Quad) :
    (hT.toSimpleCycle b hb q).cells.length = 4 * bs.length :=
  (hT.induces_isCycle b hb q).1.toSimpleCycle_length

end InductiveBlockTree

/-! ## Section 4: Rooted Parent-Pointer Trees → `InductiveBlockTree` (Leaf-Peeling Induction) -/

/-- Find the child `b ∈ bs` attached to wall `(u, q)` under parent map `par`, if any. -/
def findChildAtWall {B : Type} [DecidableEq B] (par : B → Option (B × Quad))
    (u : B) (q : Quad) : List B → Option B
  | []      => none
  | b :: bs => if par b = some (u, q) then some b else findChildAtWall par u q bs

theorem findChildAtWall_some_iff {B : Type} [DecidableEq B]
    {par : B → Option (B × Quad)} {u : B} {q : Quad} {bs : List B}
    (huniq : ∀ b₁, b₁ ∈ bs → ∀ b₂, b₂ ∈ bs → par b₁ = some (u, q) → par b₂ = some (u, q) → b₁ = b₂)
    (v : B) :
    findChildAtWall par u q bs = some v ↔ (v ∈ bs ∧ par v = some (u, q)) := by
  induction bs with
  | nil => simp [findChildAtWall]
  | cons b rest ih =>
    unfold findChildAtWall
    if hb : par b = some (u, q) then
      simp only [hb, ↓reduceIte, Option.some.injEq, List.mem_cons]
      constructor
      · intro hv
        subst hv
        exact ⟨Or.inl rfl, hb⟩
      · rintro ⟨hmem, hpv⟩
        cases hmem with
        | inl heq => exact heq.symm
        | inr hrest =>
          exact huniq b (List.Mem.head _) v (List.Mem.tail _ hrest) hb hpv
    else
      simp only [hb, ↓reduceIte, List.mem_cons]
      have ih' := ih (fun b₁ hb₁ b₂ hb₂ => huniq b₁ (List.Mem.tail _ hb₁) b₂ (List.Mem.tail _ hb₂))
      rw [ih']
      constructor
      · rintro ⟨hmem, hpv⟩
        exact ⟨Or.inr hmem, hpv⟩
      · rintro ⟨hmem, hpv⟩
        cases hmem with
        | inl heq => subst heq; exact False.elim (hb hpv)
        | inr hrest => exact ⟨hrest, hpv⟩

/--
Specification of a finite rooted parent-pointer tree on `bs : List B`:
`par b = some (p, q)` means parent `p`'s wall `q` bridges to child `b`'s wall `qOpp q`.
-/
structure ParentTreeSpec (B : Type) [DecidableEq B] where
  bs           : List B
  nodup        : ListNodup bs
  root         : B
  root_mem     : root ∈ bs
  par          : B → Option (B × Quad)
  depth        : B → Nat
  root_par     : par root = none
  root_depth   : depth root = 0
  non_root_par : ∀ b, b ∈ bs → b ≠ root →
                   ∃ p q, par b = some (p, q) ∧ p ∈ bs ∧ depth p < depth b
  wall_unique  : ∀ b₁, b₁ ∈ bs → ∀ b₂, b₂ ∈ bs → ∀ p q,
                   par b₁ = some (p, q) → par b₂ = some (p, q) → b₁ = b₂
  wall_avail   : ∀ b, b ∈ bs → ∀ c, c ∈ bs → ∀ p q,
                   par b = some (p, q) → par c ≠ some (b, qOpp q)

namespace ParentTreeSpec

/-- Induced symmetric `BlockGraph` of a `ParentTreeSpec`. -/
def toBlockGraph {B : Type} [DecidableEq B] (T : ParentTreeSpec B) : BlockGraph B where
  link u q :=
    if u ∈ T.bs then
      match findChildAtWall T.par u q T.bs with
      | some c => some c
      | none   =>
        match T.par u with
        | some (p, q₀) => if q = qOpp q₀ ∧ p ∈ T.bs then some p else none
        | none         => none
    else none
  link_symm u q v hlink := by
    if hu : u ∈ T.bs then
      simp only [hu, ↓reduceIte] at hlink
      cases hchild : findChildAtWall T.par u q T.bs with
      | some c =>
        rw [hchild] at hlink
        injection hlink with hc
        subst hc
        have ⟨hc_mem, hparc⟩ :=
          (findChildAtWall_some_iff
            (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ u q) c).mp hchild
        have hno_grand : findChildAtWall T.par c (qOpp q) T.bs = none := by
          cases hg : findChildAtWall T.par c (qOpp q) T.bs with
          | none => rfl
          | some g =>
            have ⟨hg_mem, hparg⟩ :=
              (findChildAtWall_some_iff
                (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ c (qOpp q)) g).mp hg
            exact False.elim (T.wall_avail c hc_mem g hg_mem u q hparc hparg)
        simp [hc_mem, hno_grand, hparc, hu]
      | none =>
        rw [hchild] at hlink
        cases hparu : T.par u with
        | none => simp [hparu] at hlink
        | some pq =>
          rcases pq with ⟨p, q₀⟩
          rw [hparu] at hlink
          if hcond : q = qOpp q₀ ∧ p ∈ T.bs then
            rcases hcond with ⟨rfl, hp_mem⟩
            simp only [qOpp_qOpp, true_and, hp_mem, ↓reduceIte, Option.some.injEq] at hlink
            subst hlink
            have hfind : findChildAtWall T.par p q₀ T.bs = some u :=
              (findChildAtWall_some_iff
                (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ p q₀) u).mpr ⟨hu, hparu⟩
            simp [hp_mem, qOpp_qOpp, hfind]
          else
            simp [hcond] at hlink
    else
      simp [hu] at hlink

private def eraseOne {α : Type} [DecidableEq α] (v : α) : List α → List α
  | []      => []
  | x :: xs => if x = v then xs else x :: eraseOne v xs

private theorem mem_eraseOne_iff {α : Type} [DecidableEq α] {v : α} :
    ∀ {xs : List α}, ListNodup xs → ∀ x, x ∈ eraseOne v xs ↔ (x ∈ xs ∧ x ≠ v)
  | [], _, x => by simp [eraseOne]
  | a :: as, ListNodup.cons ha has, x => by
    unfold eraseOne
    if hav : a = v then
      subst hav
      simp only [↓reduceIte, List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun hxa => ha (hxa ▸ hx)⟩
      · rintro ⟨hmem, hne⟩
        cases hmem with
        | inl heq => exact False.elim (hne heq)
        | inr hrest => exact hrest
    else
      simp only [hav, ↓reduceIte, List.mem_cons]
      rw [mem_eraseOne_iff has x]
      constructor
      · intro h
        cases h with
        | inl hxa => subst hxa; exact ⟨Or.inl rfl, hav⟩
        | inr hr => exact ⟨Or.inr hr.1, hr.2⟩
      · rintro ⟨hmem, hne⟩
        cases hmem with
        | inl hxa => exact Or.inl hxa
        | inr hr => exact Or.inr ⟨hr, hne⟩

private theorem nodup_eraseOne {α : Type} [DecidableEq α] {v : α} :
    ∀ {xs : List α}, ListNodup xs → ListNodup (eraseOne v xs)
  | [], _ => ListNodup.nil
  | a :: as, ListNodup.cons ha has => by
    unfold eraseOne
    if hav : a = v then
      simp only [hav, ↓reduceIte]
      exact has
    else
      simp only [hav, ↓reduceIte]
      refine ListNodup.cons ?_ (nodup_eraseOne has)
      intro hmem
      exact ha ((mem_eraseOne_iff has a).mp hmem).1

private theorem length_eraseOne {α : Type} [DecidableEq α] {v : α} :
    ∀ {xs : List α}, v ∈ xs → (eraseOne v xs).length + 1 = xs.length
  | [], h => nomatch h
  | a :: as, h => by
    unfold eraseOne
    if hav : a = v then
      simp [hav]
    else
      simp only [List.mem_cons] at h
      cases h with
      | inl heq => exact False.elim (hav heq.symm)
      | inr has =>
        simp only [hav, ↓reduceIte, List.length_cons]
        have ih := length_eraseOne has
        omega

private theorem exists_max_depth {B : Type} (depth : B → Nat) :
    ∀ (xs : List B), xs ≠ [] → ∃ v, v ∈ xs ∧ ∀ w, w ∈ xs → depth w ≤ depth v
  | [], hne => False.elim (hne rfl)
  | [x], _ => ⟨x, List.Mem.head [], fun w hw => by
      simp only [List.mem_singleton] at hw; subst hw; exact Nat.le_refl _⟩
  | x :: y :: rest, _ => by
    obtain ⟨v, hv_mem, hv_max⟩ := exists_max_depth depth (y :: rest) (fun h => nomatch h)
    if hxv : depth v ≤ depth x then
      refine ⟨x, List.Mem.head _, fun w hw => ?_⟩
      cases hw with
      | head => exact Nat.le_refl _
      | tail _ hw' => exact Nat.le_trans (hv_max w hw') hxv
    else
      refine ⟨v, List.Mem.tail x hv_mem, fun w hw => ?_⟩
      cases hw with
      | head => omega
      | tail _ hw' => exact hv_max w hw'

private theorem exists_ne_of_length_ge_two {B : Type} [DecidableEq B] (r : B) :
    ∀ {xs : List B}, ListNodup xs → 2 ≤ xs.length → ∃ w, w ∈ xs ∧ w ≠ r
  | [], _, hlen => by simp at hlen
  | [_], _, hlen => by simp at hlen
  | x :: y :: rest, ListNodup.cons hx _, _ => by
    if hxr : x = r then
      refine ⟨y, List.Mem.tail x (List.Mem.head rest), ?_⟩
      intro hyr
      rw [← hxr] at hyr
      exact hx (hyr ▸ List.Mem.head rest)
    else
      exact ⟨x, List.Mem.head _, hxr⟩

/--
Every finite `ParentTreeSpec` can be reconstructed as an `InductiveBlockTree`
having the exact same link table (and hence identical `nextCell` map) and vertex set!
-/
theorem exists_inductiveBlockTree {B : Type} [DecidableEq B] (T : ParentTreeSpec B) :
    ∃ (bs' : List B) (G' : BlockGraph B),
      InductiveBlockTree bs' G' ∧
      bs'.length = T.bs.length ∧
      (∀ b, b ∈ bs' ↔ b ∈ T.bs) ∧
      (∀ b q, G'.link b q = T.toBlockGraph.link b q) := by
  suffices haux : ∀ (n : Nat) (T : ParentTreeSpec B), T.bs.length = n →
      ∃ (bs' : List B) (G' : BlockGraph B),
        InductiveBlockTree bs' G' ∧
        bs'.length = T.bs.length ∧
        (∀ b, b ∈ bs' ↔ b ∈ T.bs) ∧
        (∀ b q, G'.link b q = T.toBlockGraph.link b q) by
    exact haux T.bs.length T rfl
  intro n
  induction n with
  | zero =>
    intro T hlen
    have hmem := T.root_mem
    cases hbs : T.bs with
    | nil => rw [hbs] at hmem; nomatch hmem
    | cons _ _ => rw [hbs] at hlen; simp at hlen
  | succ m ihm =>
    intro T hlen
    cases m with
    | zero =>
      -- Single-vertex tree `[T.root]`
      refine ⟨[T.root], emptyBlockGraph B, InductiveBlockTree.single T.root, ?_, ?_, ?_⟩
      · simp [hlen]
      · intro b
        cases hbs : T.bs with
        | nil => rw [hbs] at hlen; simp at hlen
        | cons x xs =>
          rw [hbs] at hlen
          cases xs with
          | nil =>
            have hrm := T.root_mem
            rw [hbs, List.mem_singleton] at hrm
            subst hrm
            simp
          | cons _ _ => simp at hlen
      · intro b q
        have hbs_eq : T.bs = [T.root] := by
          cases hbs : T.bs with
          | nil => rw [hbs] at hlen; simp at hlen
          | cons x xs =>
            rw [hbs] at hlen
            cases xs with
            | nil =>
              have hrm := T.root_mem
              rw [hbs, List.mem_singleton] at hrm
              rw [hrm]
            | cons _ _ => simp at hlen
        simp only [emptyBlockGraph, toBlockGraph, hbs_eq, List.mem_singleton]
        if hb : b = T.root then
          subst hb
          simp [findChildAtWall, T.root_par]
        else
          simp [hb]
    | succ k =>
      -- `T.bs.length = k + 2 ≥ 2`: peel a maximum-depth leaf `v ≠ T.root`
      have hne_nil : T.bs ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      obtain ⟨v, hv_mem, hv_max⟩ := exists_max_depth T.depth T.bs hne_nil
      obtain ⟨w, hw_mem, hw_ne⟩ := exists_ne_of_length_ge_two T.root T.nodup (by omega)
      have hv_ne_root : v ≠ T.root := by
        intro hvr
        obtain ⟨pw, qw, _, _, hlt⟩ := T.non_root_par w hw_mem hw_ne
        have hle : T.depth w ≤ T.depth v := hv_max w hw_mem
        rw [hvr, T.root_depth] at hle
        omega
      have hv_leaf : ∀ c, c ∈ T.bs → ∀ q', T.par c ≠ some (v, q') := by
        intro c hc q' hparc
        if hcr : c = T.root then
          rw [hcr, T.root_par] at hparc
          nomatch hparc
        else
          obtain ⟨p, q'', hp, _, hlt⟩ := T.non_root_par c hc hcr
          rw [hparc] at hp
          injection hp with hp'
          rcases Prod.mk.inj hp' with ⟨rfl, _⟩
          have hle := hv_max c hc
          omega
      obtain ⟨u, q, hparv, hu_mem, hduv⟩ := T.non_root_par v hv_mem hv_ne_root
      have huv_ne : u ≠ v := fun heq => by subst heq; omega
      let bsSub := eraseOne v T.bs
      have hSubMem : ∀ x, x ∈ bsSub ↔ (x ∈ T.bs ∧ x ≠ v) := mem_eraseOne_iff T.nodup
      have hSubLen : bsSub.length = k + 1 := by
        dsimp only [bsSub]
        have hl := length_eraseOne hv_mem
        omega
      let TSub : ParentTreeSpec B := {
        bs           := bsSub
        nodup        := nodup_eraseOne T.nodup
        root         := T.root
        root_mem     := (hSubMem T.root).mpr ⟨T.root_mem, hv_ne_root.symm⟩
        par          := T.par
        depth        := T.depth
        root_par     := T.root_par
        root_depth   := T.root_depth
        non_root_par := fun b hb hbr => by
          have ⟨hbT, _⟩ := (hSubMem b).mp hb
          obtain ⟨p, qb, hpb, hpT, hlt⟩ := T.non_root_par b hbT hbr
          have hp_ne_v : p ≠ v := fun hpv => hv_leaf b hbT qb (hpv ▸ hpb)
          exact ⟨p, qb, hpb, (hSubMem p).mpr ⟨hpT, hp_ne_v⟩, hlt⟩
        wall_unique  := fun b₁ hb₁ b₂ hb₂ p qp h1 h2 =>
          T.wall_unique b₁ ((hSubMem b₁).mp hb₁).1 b₂ ((hSubMem b₂).mp hb₂).1 p qp h1 h2
        wall_avail   := fun b hb c hc p qp h1 =>
          T.wall_avail b ((hSubMem b).mp hb).1 c ((hSubMem c).mp hc).1 p qp h1
      }
      obtain ⟨bs', G', hTree', hLen', hMem', hLink'⟩ := ihm TSub hSubLen
      have hu_mem' : u ∈ bs' := (hMem' u).mpr ((hSubMem u).mpr ⟨hu_mem, huv_ne⟩)
      have hv_fresh' : v ∉ bs' := fun hv' => ((hSubMem v).mp ((hMem' v).mp hv')).2 rfl
      have hu_free' : G'.link u q = none := by
        rw [hLink' u q]
        have hu_sub : u ∈ bsSub := (hSubMem u).mpr ⟨hu_mem, huv_ne⟩
        unfold toBlockGraph
        simp only [show TSub.bs = bsSub from rfl, show TSub.par = T.par from rfl, hu_sub, ↓reduceIte]
        have hno_child : findChildAtWall T.par u q bsSub = none := by
          cases hf : findChildAtWall T.par u q bsSub with
          | none => rfl
          | some c =>
            have ⟨hc_sub, hparc⟩ :=
              (findChildAtWall_some_iff
                (fun b₁ hb₁ b₂ hb₂ => TSub.wall_unique b₁ hb₁ b₂ hb₂ u q) c).mp hf
            have ⟨hc_T, hc_nev⟩ := (hSubMem c).mp hc_sub
            exact False.elim (hc_nev (T.wall_unique c hc_T v hv_mem u q hparc hparv))
        rw [hno_child]
        cases hparu : T.par u with
        | none => rfl
        | some pq =>
          rcases pq with ⟨p₀, q₀⟩
          have hqne : q ≠ qOpp q₀ := by
            intro hqeq
            rw [hqeq] at hparv
            exact T.wall_avail u hu_mem v hv_mem p₀ q₀ hparu hparv
          simp [hqne]
      have hv_free' : G'.link v (qOpp q) = none :=
        link_none_of_not_active hTree'.activeIn hv_fresh' (qOpp q)
      let GFull := addEdge G' u v q huv_ne hu_free' hv_free'
      refine ⟨v :: bs', GFull,
        InductiveBlockTree.attachLeaf hTree' u v q hu_mem' hv_fresh' huv_ne hu_free' hv_free',
        ?_, ?_, ?_⟩
      · simp only [List.length_cons, hLen', show TSub.bs = bsSub from rfl, hSubLen, hlen]
      · intro b
        simp only [List.mem_cons, hMem', show TSub.bs = bsSub from rfl, hSubMem]
        constructor
        · intro h
          cases h with
          | inl hbv => subst hbv; exact hv_mem
          | inr hb => exact hb.1
        · intro hbT
          if hbv : b = v then exact Or.inl hbv else exact Or.inr ⟨hbT, hbv⟩
      · intro b q'
        unfold GFull addEdge
        if h1 : b = u ∧ q' = q then
          rcases h1 with ⟨rfl, rfl⟩
          simp only [true_and, ↓reduceIte]
          have hfind : findChildAtWall T.par b q' T.bs = some v :=
            (findChildAtWall_some_iff
              (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ b q') v).mpr ⟨hv_mem, hparv⟩
          simp [toBlockGraph, hu_mem, hfind]
        else if h2 : b = v ∧ q' = qOpp q then
          rcases h2 with ⟨rfl, rfl⟩
          simp only [h1, ↓reduceIte, true_and]
          have hno : findChildAtWall T.par b (qOpp q) T.bs = none := by
            cases hf : findChildAtWall T.par b (qOpp q) T.bs with
            | none => rfl
            | some c =>
              have ⟨hc_mem, hparc⟩ :=
                (findChildAtWall_some_iff
                  (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ b (qOpp q)) c).mp hf
              exact False.elim (hv_leaf c hc_mem (qOpp q) hparc)
          simp [toBlockGraph, hv_mem, hno, hparv, hu_mem]
        else
          simp only [h1, h2, ↓reduceIte, hLink' b q']
          if hbv : b = v then
            subst hbv
            have hnotSub : b ∉ TSub.bs := fun h => ((hSubMem b).mp h).2 rfl
            have hnoT : findChildAtWall T.par b q' T.bs = none := by
              cases hf : findChildAtWall T.par b q' T.bs with
              | none => rfl
              | some c =>
                have ⟨hc_mem, hparc⟩ :=
                  (findChildAtWall_some_iff
                    (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ b q') c).mp hf
                exact False.elim (hv_leaf c hc_mem q' hparc)
            have hqne : q' ≠ qOpp q := fun hq => h2 ⟨rfl, hq⟩
            simp [toBlockGraph, hnotSub, hv_mem, hnoT, hparv, hqne]
          else if hbT : b ∈ T.bs then
            have hbSub : b ∈ TSub.bs := (hSubMem b).mpr ⟨hbT, hbv⟩
            unfold toBlockGraph
            simp only [hbSub, hbT, ↓reduceIte, show TSub.par = T.par from rfl]
            have hfind_eq : findChildAtWall T.par b q' TSub.bs = findChildAtWall T.par b q' T.bs := by
              cases hfT : findChildAtWall T.par b q' T.bs with
              | none =>
                cases hfS : findChildAtWall T.par b q' TSub.bs with
                | none => rfl
                | some c =>
                  have ⟨hcS, hparc⟩ :=
                    (findChildAtWall_some_iff
                      (fun b₁ hb₁ b₂ hb₂ => TSub.wall_unique b₁ hb₁ b₂ hb₂ b q') c).mp hfS
                  have hfT' := (findChildAtWall_some_iff
                    (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ b q') c).mpr
                    ⟨((hSubMem c).mp hcS).1, hparc⟩
                  rw [hfT] at hfT'
                  nomatch hfT'
              | some c =>
                have ⟨hcT, hparc⟩ :=
                  (findChildAtWall_some_iff
                    (fun b₁ hb₁ b₂ hb₂ => T.wall_unique b₁ hb₁ b₂ hb₂ b q') c).mp hfT
                have hcv : c ≠ v := by
                  intro hcv_eq
                  subst hcv_eq
                  rw [hparv] at hparc
                  injection hparc with hp'
                  rcases Prod.mk.inj hp' with ⟨rfl, rfl⟩
                  exact h1 ⟨rfl, rfl⟩
                exact (findChildAtWall_some_iff
                  (fun b₁ hb₁ b₂ hb₂ => TSub.wall_unique b₁ hb₁ b₂ hb₂ b q') c).mpr
                  ⟨(hSubMem c).mpr ⟨hcT, hcv⟩, hparc⟩
            rw [hfind_eq]
            cases findChildAtWall T.par b q' T.bs with
            | some _ => rfl
            | none =>
              cases hparb : T.par b with
              | none => rfl
              | some pq =>
                rcases pq with ⟨p₀, q₀⟩
                have hpv : p₀ ≠ v := fun hpv_eq => hv_leaf b hbT q₀ (hpv_eq ▸ hparb)
                have hp_iff : p₀ ∈ TSub.bs ↔ p₀ ∈ T.bs :=
                  ⟨fun h => ((hSubMem p₀).mp h).1, fun h => (hSubMem p₀).mpr ⟨h, hpv⟩⟩
                simp [hp_iff]
          else
            have hnotSub : b ∉ TSub.bs := fun h => hbT ((hSubMem b).mp h).1
            simp [toBlockGraph, hnotSub, hbT]

/--
**Rooted Spanning-Tree Cycle Theorem (`ParentTreeSpec.induces_isCycle`)**:
Every finite `ParentTreeSpec` of `k = T.bs.length` 2×2 blocks induces a SINGLE
Hamiltonian `IsCycle` of exact length `4 * k` visiting `{c : BlockCell B | c.1 ∈ T.bs}`.
-/
theorem induces_isCycle {B : Type} [DecidableEq B] (T : ParentTreeSpec B) :
    ∀ b, b ∈ T.bs → ∀ q : Quad,
      IsCycle (nextCell T.toBlockGraph) (b, q) (4 * T.bs.length) ∧
      ∀ c : BlockCell B,
        (∃ k, k < 4 * T.bs.length ∧ iter (nextCell T.toBlockGraph) k (b, q) = c) ↔
          c.1 ∈ T.bs := by
  obtain ⟨bs', G', hTree', hLen', hMem', hLink'⟩ := T.exists_inductiveBlockTree
  have hNext : ∀ x, nextCell G' x = nextCell T.toBlockGraph x := by
    intro ⟨x, qx⟩
    simp [nextCell, localTurn, crossSwap, hLink']
  intro b hb q
  obtain ⟨hCyc', hOrb'⟩ := hTree'.induces_isCycle b ((hMem' b).mpr hb) q
  rw [hLen'] at hCyc' hOrb'
  refine ⟨hCyc'.congr (fun n => iter_congr_fun hNext n (b, q)), ?_⟩
  intro c
  simp only [← iter_congr_fun hNext _ (b, q), hOrb' c, hMem']

end ParentTreeSpec

/-! ## Section 5: Raid-Detour Excursion Splicing Lemma -/

/--
Construct the spliced `BlockGraph` attaching a disjoint raid tree `(s_blocks, G_S)`
to `(B_C, G_C)` across bridge wall `(u, q) ↔ (v, qOpp q)`.
-/
def spliceRaidGraph {B : Type} [DecidableEq B]
    (G_C G_S : BlockGraph B) (B_C : BlockSet B) (s_blocks : List B)
    (hActC : ActiveIn G_C B_C) (hTreeS : InductiveBlockTree s_blocks G_S)
    (hDisj : Disjoint B_C (fun w => w ∈ s_blocks))
    (u v : B) (q : Quad)
    (hu_in_C : B_C u) (hv_in_S : v ∈ s_blocks)
    (hu_free : G_C.link u q = none) (hv_free : G_S.link v (qOpp q) = none) :
    BlockGraph B :=
  let G_union := unionBlockGraph G_C G_S B_C (fun w => w ∈ s_blocks) hActC hTreeS.activeIn hDisj
  have hne : u ≠ v := fun heq => hDisj u hu_in_C (heq ▸ hv_in_S)
  have hu_u : G_union.link u q = none := by
    unfold G_union unionBlockGraph
    have hnotS : u ∉ s_blocks := hDisj u hu_in_C
    simp [hu_free, link_none_of_not_active hTreeS.activeIn hnotS q]
  have hv_u : G_union.link v (qOpp q) = none := by
    unfold G_union unionBlockGraph
    have hnotC : ¬ B_C v := fun hCv => hDisj v hCv hv_in_S
    simp [link_none_of_not_active hActC hnotC (qOpp q), hv_free]
  addEdge G_union u v q hne hu_u hv_u

theorem nextCell_spliceRaidGraph {B : Type} [DecidableEq B]
    (G_C G_S : BlockGraph B) (B_C : BlockSet B) (s_blocks : List B)
    (hActC : ActiveIn G_C B_C) (hTreeS : InductiveBlockTree s_blocks G_S)
    (hDisj : Disjoint B_C (fun w => w ∈ s_blocks))
    (u v : B) (q : Quad)
    (hu_in_C : B_C u) (hv_in_S : v ∈ s_blocks)
    (hu_free : G_C.link u q = none) (hv_free : G_S.link v (qOpp q) = none)
    (x : BlockCell B) :
    nextCell
      (spliceRaidGraph G_C G_S B_C s_blocks hActC hTreeS hDisj u v q
        hu_in_C hv_in_S hu_free hv_free) x =
      swap (u, q) (v, qOpp q)
        (nextCell (unionBlockGraph G_C G_S B_C (fun w => w ∈ s_blocks) hActC hTreeS.activeIn hDisj) x) := by
  unfold spliceRaidGraph
  exact nextCell_addEdge _ u v q _ _ _ x

theorem activeIn_spliceRaidGraph {B : Type} [DecidableEq B]
    (G_C G_S : BlockGraph B) (B_C : BlockSet B) (s_blocks : List B)
    (hActC : ActiveIn G_C B_C) (hTreeS : InductiveBlockTree s_blocks G_S)
    (hDisj : Disjoint B_C (fun w => w ∈ s_blocks))
    (u v : B) (q : Quad)
    (hu_in_C : B_C u) (hv_in_S : v ∈ s_blocks)
    (hu_free : G_C.link u q = none) (hv_free : G_S.link v (qOpp q) = none) :
    ActiveIn
      (spliceRaidGraph G_C G_S B_C s_blocks hActC hTreeS hDisj u v q
        hu_in_C hv_in_S hu_free hv_free)
      (SetUnion B_C (fun w => w ∈ s_blocks)) := by
  unfold spliceRaidGraph
  apply activeIn_addEdge (activeIn_unionBlockGraph hActC hTreeS.activeIn hDisj)
  · exact Or.inl hu_in_C
  · exact Or.inr hv_in_S

/--
**Raid-Detour Excursion Splicing Theorem (`raid_detour_splicing`)**:
Attaching a disjoint raid tree `S` of `|S| = s_blocks.length` blocks via one bridge edge
`(u, q) ↔ (v, qOpp q)` to an existing cycle `C` of length `L_C` on `G_C`:
1. Produces a single simple cycle of exact length `L_C + 4 * |S|` starting at
   `c_launch = (u, qPrev q)` (and at any basepoint of `C`),
2. Enters `(v, qOpp q)` on step `1`,
3. Visits all `4 * |S|` cells of `S` during steps `1 .. 4 * |S|`,
4. Returns after `4 * |S| + 1` steps to `(u, q) = nextCell G_C c_launch` (the exact
   successor cell of `c_launch` on `C`!),
5. Follows `C` unchanged for the remaining steps of the cycle.
-/
theorem raid_detour_splicing {B : Type} [DecidableEq B]
    (G_C G_S : BlockGraph B) (B_C : BlockSet B) (s_blocks : List B)
    (hActC : ActiveIn G_C B_C) (hTreeS : InductiveBlockTree s_blocks G_S)
    (hDisj : Disjoint B_C (fun w => w ∈ s_blocks))
    (c_base : BlockCell B) (L_C : Nat)
    (hCycC : IsCycle (nextCell G_C) c_base L_C)
    (hBaseInC : B_C c_base.1)
    (u v : B) (q : Quad)
    (hu_on_C : ∃ d, d < L_C ∧ iter (nextCell G_C) d c_base = (u, q))
    (hv_in_S : v ∈ s_blocks)
    (hu_free : G_C.link u q = none) (hv_free : G_S.link v (qOpp q) = none) :
    let G' := spliceRaidGraph G_C G_S B_C s_blocks hActC hTreeS hDisj
                u v q (by
                  obtain ⟨d, _, hd⟩ := hu_on_C
                  have h := iter_nextCell_preserves_active hActC d hBaseInC
                  rw [hd] at h
                  exact h) hv_in_S hu_free hv_free
    let c_launch : BlockCell B := (u, qPrev q)
    -- 1. Single merged simple cycle of length `L_C + 4 * |S|` (at both `c_launch` and `c_base`)
    IsCycle (nextCell G') c_launch (L_C + 4 * s_blocks.length) ∧
    IsCycle (nextCell G') c_base (L_C + 4 * s_blocks.length) ∧
    -- 2. Step 1 crosses the bridge into `S`
    iter (nextCell G') 1 c_launch = (v, qOpp q) ∧
    -- 3. Steps `1 .. 4 * |S|` traverse all `4 * |S|` cells of `S`
    (∀ j, j < 4 * s_blocks.length →
      iter (nextCell G') (1 + j) c_launch = iter (nextCell G_S) j (v, qOpp q)) ∧
    (∀ c : BlockCell B,
      (∃ j, j < 4 * s_blocks.length ∧ iter (nextCell G') (1 + j) c_launch = c) ↔
        c.1 ∈ s_blocks) ∧
    -- 4. Excursion of `4 * |S| + 1` steps returns to the exact next cell on `C`
    iter (nextCell G') (4 * s_blocks.length + 1) c_launch = nextCell G_C c_launch ∧
    nextCell G_C c_launch = (u, q) ∧
    -- 5. Remainder of cycle follows `C` unchanged
    (∀ r, r < L_C →
      iter (nextCell G') (4 * s_blocks.length + 1 + r) c_launch =
        iter (nextCell G_C) (1 + r) c_launch) ∧
    -- 6. Exact visited cell set of the merged cycle
    (∀ c : BlockCell B,
      (∃ t, t < L_C + 4 * s_blocks.length ∧ iter (nextCell G') t c_base = c) ↔
        ((∃ t, t < L_C ∧ iter (nextCell G_C) t c_base = c) ∨ c.1 ∈ s_blocks)) := by
  intro G' c_launch
  have hu_in_C : B_C u := by
    obtain ⟨d, _, hd⟩ := hu_on_C
    have h := iter_nextCell_preserves_active hActC d hBaseInC
    rw [hd] at h
    exact h
  obtain ⟨d₀, hd₀, hd₀_eq⟩ := hu_on_C
  let G_u := unionBlockGraph G_C G_S B_C (fun w => w ∈ s_blocks) hActC hTreeS.activeIn hDisj
  let a : BlockCell B := (u, q)
  let bS : BlockCell B := (v, qOpp q)
  have hLaunchNextC : nextCell G_C c_launch = a := by
    unfold c_launch a nextCell localTurn crossSwap
    simp [qNext_qPrev, hu_free]
  have hCycA_C : IsCycle (nextCell G_C) a L_C := by
    dsimp only [a]
    rw [← hd₀_eq]
    exact hCycC.shift d₀
  have hIterU_C : ∀ n (x : BlockCell B), B_C x.1 →
      iter (nextCell G_u) n x = iter (nextCell G_C) n x := fun n _ hx =>
    iter_congr_on_orbit
      (fun y hy => nextCell_union_left hActC hTreeS.activeIn hDisj hy)
      (fun y hy => by
        rw [nextCell_union_left hActC hTreeS.activeIn hDisj hy]
        exact nextCell_preserves_active hActC hy)
      n hx
  have hIterU_S : ∀ n (x : BlockCell B), x.1 ∈ s_blocks →
      iter (nextCell G_u) n x = iter (nextCell G_S) n x := fun n _ hx =>
    iter_congr_on_orbit
      (fun y hy => nextCell_union_right hActC hTreeS.activeIn hDisj hy)
      (fun y hy => by
        rw [nextCell_union_right hActC hTreeS.activeIn hDisj hy]
        exact nextCell_preserves_active hTreeS.activeIn hy)
      n hx
  have hCycA_U : IsCycle (nextCell G_u) a L_C :=
    hCycA_C.congr (fun n => (hIterU_C n a hu_in_C).symm)
  obtain ⟨hCycB_S, hOrbB_S⟩ := hTreeS.induces_isCycle v hv_in_S (qOpp q)
  have hCycB_U : IsCycle (nextCell G_u) bS (4 * s_blocks.length) :=
    hCycB_S.congr (fun n => (hIterU_S n bS hv_in_S).symm)
  have hDisjOrbits : DisjointOrbits (nextCell G_u) a bS L_C (4 * s_blocks.length) := by
    refine { x_avoids_y := ?_, y_avoids_x := ?_ }
    · intro k _ heq
      rw [hIterU_C k a hu_in_C] at heq
      have hBC : B_C (iter (nextCell G_C) k a).1 :=
        iter_nextCell_preserves_active hActC k hu_in_C
      rw [heq] at hBC
      exact hDisj v hBC hv_in_S
    · intro k _ heq
      rw [hIterU_S k bS hv_in_S] at heq
      have hBS : (iter (nextCell G_S) k bS).1 ∈ s_blocks :=
        iter_nextCell_preserves_active hTreeS.activeIn k hv_in_S
      rw [heq] at hBS
      exact hDisj u hu_in_C hBS
  have hNextG' : ∀ x, swap a bS (nextCell G_u x) = nextCell G' x := fun x =>
    (nextCell_spliceRaidGraph G_C G_S B_C s_blocks hActC hTreeS hDisj
      u v q _ hv_in_S hu_free hv_free x).symm
  obtain ⟨hMergedRaw, hSegA_raw, hSegB_raw⟩ :=
    splice_merges_disjoint_cycles (nextCell G_u) a bS L_C (4 * s_blocks.length)
      hCycA_U hCycB_U hDisjOrbits
  have hCycA_G' : IsCycle (nextCell G') a (L_C + 4 * s_blocks.length) :=
    hMergedRaw.congr (fun n => iter_congr_fun hNextG' n a)
  have hSegA : ∀ k, k < L_C → iter (nextCell G') k a = iter (nextCell G_C) k a := by
    intro k hk
    rw [← iter_congr_fun hNextG' k a, hSegA_raw k hk, hIterU_C k a hu_in_C]
  have hSegB : ∀ j, j < 4 * s_blocks.length →
      iter (nextCell G') (L_C + j) a = iter (nextCell G_S) j bS := by
    intro j hj
    rw [← iter_congr_fun hNextG' (L_C + j) a, hSegB_raw j hj, hIterU_S j bS hv_in_S]
  -- Locate `c_launch` on `a`'s cycle at index `L_C - 1`
  have hc_launch_eq : iter (nextCell G') (L_C - 1) a = c_launch := by
    have hlt : L_C - 1 < L_C := Nat.sub_lt hCycA_C.pos (by decide)
    rw [hSegA (L_C - 1) hlt]
    have hper : nextCell G_C (iter (nextCell G_C) (L_C - 1) a) = nextCell G_C c_launch := by
      rw [hLaunchNextC]
      have h1 : (L_C - 1) + 1 = L_C := Nat.sub_add_cancel hCycA_C.pos
      calc nextCell G_C (iter (nextCell G_C) (L_C - 1) a)
        _ = iter (nextCell G_C) ((L_C - 1) + 1) a := rfl
        _ = iter (nextCell G_C) L_C a := by rw [h1]
        _ = a := hCycA_C.per
    exact nextCell_injective G_C hper
  have hCycLaunch : IsCycle (nextCell G') c_launch (L_C + 4 * s_blocks.length) := by
    rw [← hc_launch_eq]
    exact hCycA_G'.shift (L_C - 1)
  -- Locate `c_base` on `a`'s cycle at index `(L_C - d₀) % L_C < L_C`
  have hc_base_on_A : iter (nextCell G') ((L_C - d₀) % L_C) a = c_base := by
    have hlt : (L_C - d₀) % L_C < L_C := Nat.mod_lt _ hCycA_C.pos
    rw [hSegA _ hlt]
    dsimp only [a]
    rw [← hd₀_eq, ← iter_mod_period (hCycC.shift d₀).pos (hCycC.shift d₀).per, ← iter_add]
    have hsum : d₀ + (L_C - d₀) = L_C := by omega
    rw [hsum, hCycC.per]
  have hCycBase : IsCycle (nextCell G') c_base (L_C + 4 * s_blocks.length) := by
    rw [← hc_base_on_A]
    exact hCycA_G'.shift ((L_C - d₀) % L_C)
  -- Step 1 from `c_launch` lands at `bS = (v, qOpp q)`
  have hStep1 : nextCell G' c_launch = bS := by
    rw [← hNextG' c_launch, nextCell_union_left hActC hTreeS.activeIn hDisj hu_in_C,
        hLaunchNextC, swap_left]
  -- Steps `1 + j` from `c_launch` equal `iter (nextCell G') (L_C + j) a`
  have hStep1_add : ∀ m, iter (nextCell G') (1 + m) c_launch = iter (nextCell G') (L_C + m) a := by
    intro m
    rw [iter_add (nextCell G') 1 m c_launch]
    have h1 : iter (nextCell G') 1 c_launch = iter (nextCell G') L_C a := by
      have hL : L_C = (L_C - 1) + 1 := (Nat.sub_add_cancel hCycA_C.pos).symm
      conv => rhs; rw [hL, iter_add, hc_launch_eq]
    rw [h1, ← iter_add]
  have hExcursion : ∀ j, j < 4 * s_blocks.length →
      iter (nextCell G') (1 + j) c_launch = iter (nextCell G_S) j bS := by
    intro j hj
    rw [hStep1_add j, hSegB j hj]
  have hExcursionMem : ∀ c : BlockCell B,
      (∃ j, j < 4 * s_blocks.length ∧ iter (nextCell G') (1 + j) c_launch = c) ↔
        c.1 ∈ s_blocks := by
    intro c
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [hExcursion j hj]
      exact (hOrbB_S _).mp ⟨j, hj, rfl⟩
    · intro hcS
      obtain ⟨j, hj, hj_eq⟩ := (hOrbB_S c).mpr hcS
      refine ⟨j, hj, ?_⟩
      rw [hExcursion j hj, hj_eq]
  have hReturn : iter (nextCell G') (4 * s_blocks.length + 1) c_launch = a := by
    rw [Nat.add_comm _ 1, hStep1_add (4 * s_blocks.length), hCycA_G'.per]
  have hRemainder : ∀ r, r < L_C →
      iter (nextCell G') (4 * s_blocks.length + 1 + r) c_launch =
        iter (nextCell G_C) (1 + r) c_launch := by
    intro r hr
    rw [iter_add (nextCell G') (4 * s_blocks.length + 1) r c_launch, hReturn, hSegA r hr]
    rw [iter_add (nextCell G_C) 1 r c_launch]
    show iter (nextCell G_C) r a = iter (nextCell G_C) r (nextCell G_C c_launch)
    rw [hLaunchNextC]
  have hOrbMerged : ∀ c : BlockCell B,
      (∃ t, t < L_C + 4 * s_blocks.length ∧ iter (nextCell G') t c_base = c) ↔
        ((∃ t, t < L_C ∧ iter (nextCell G_C) t c_base = c) ∨ c.1 ∈ s_blocks) := by
    intro c
    have hLhs : (∃ t, t < L_C + 4 * s_blocks.length ∧ iter (nextCell G') t c_base = c) ↔
                (∃ t, t < L_C + 4 * s_blocks.length ∧ iter (nextCell G') t a = c) := by
      rw [← hc_base_on_A]
      exact hCycA_G'.orbit_iff_shift ((L_C - d₀) % L_C) c
    rw [hLhs]
    have hOrbAC : (∃ t, t < L_C ∧ iter (nextCell G_C) t a = c) ↔
                  (∃ t, t < L_C ∧ iter (nextCell G_C) t c_base = c) := by
      dsimp only [a]
      rw [← hd₀_eq]
      exact hCycC.orbit_iff_shift d₀ c
    rw [← hOrbAC]
    constructor
    · rintro ⟨t, ht, rfl⟩
      if ht1 : t < L_C then
        rw [hSegA t ht1]
        exact Or.inl ⟨t, ht1, rfl⟩
      else
        have hj : t - L_C < 4 * s_blocks.length := by omega
        have hteq : t = L_C + (t - L_C) := by omega
        rw [hteq, hSegB (t - L_C) hj]
        exact Or.inr ((hOrbB_S _).mp ⟨t - L_C, hj, rfl⟩)
    · intro h
      cases h with
      | inl hcC =>
        rcases hcC with ⟨t, ht, rfl⟩
        refine ⟨t, by omega, ?_⟩
        exact hSegA t ht
      | inr hcS =>
        obtain ⟨j, hj, rfl⟩ := (hOrbB_S c).mpr hcS
        refine ⟨L_C + j, by omega, ?_⟩
        exact hSegB j hj
  exact ⟨hCycLaunch, hCycBase, hStep1, hExcursion, hExcursionMem,
         hReturn.trans hLaunchNextC.symm, hLaunchNextC, hRemainder, hOrbMerged⟩

end SnakeProof
