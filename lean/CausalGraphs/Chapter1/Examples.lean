import CausalGraphs.Chapter1.NonTrivialFON
import CausalGraphs.Chapter1.Wires

/-!
# Examples of non-trivial FON sets

TeX (`files/chapters/c1 binary causal graphs.tex`): `ex:nontrivial-fon-two`,
`ex:nontrivial-fon-xor`, `ex:nontrivial-fon-joint`.
-/

namespace CausalGraphs

-- The finite checks below quantify over all nodes and signatures; their decidability
-- instances exceed the default search size.
set_option synthInstance.maxSize 4096

/-! ## Two fundamental nodes -/

namespace TwoFund

/-- Nodes: `f₁ = inl 0`, `f₂ = inl 1`, `a = inr 0`, `b = inr 1`, `c = inr 2`. -/
abbrev Nd := Node (Fin 2) (Fin 3)

/-- `{f₁} → a` blocked by `{f₂}`, `{f₂} → b` blocked by `{f₁}`, `{f₁, f₂} → c`. -/
def wires : Fin 3 → List (Wire (Fin 2) (Fin 3))
  | 0 => [({.inl 0}, [{.inl 1}])]
  | 1 => [({.inl 1}, [{.inl 0}])]
  | 2 => [({.inl 0, .inl 1}, [])]

def rank : Nd → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- TeX `ex:nontrivial-fon-two`: the BCG of the example. -/
def G : BCG (Fin 2) (Fin 3) :=
  .ofWires wires rank Set.univ (fun _ => 1) (by decide) (by decide)

/-- The states listed in the table of the example. -/
def table (s : Signature (Fin 2)) : State (Fin 2) (Fin 3)
  | .inl i => s i
  | .inr 0 => s 0 && !s 1
  | .inr 1 => s 1 && !s 0
  | .inr 2 => s 0 && s 1

theorem table_consistent (s : Signature (Fin 2)) : G.Consistent (table s) := by
  refine BCG.ofWires_consistent (by decide) ?_
  revert s
  decide

theorem eval_eq (s : Signature (Fin 2)) : G.eval s = table s :=
  G.consistent_unique (G.eval_consistent s).1 (table_consistent s)
    fun f => by rw [G.eval_inl]; rfl

/-- TeX `ex:nontrivial-fon-two`: `{a, b, c}` is a non-trivial FON set. -/
theorem nontrivialFON : G.IsNonTrivialFON Set.univ := by
  refine ⟨fun s t h => ?_, fun n _ htriv => ?_⟩
  · have h' : ∀ n : Fin 3, table s (.inr n) = table t (.inr n) := fun n => by
      have := congrFun h ⟨n, trivial⟩
      simpa [BCG.obsOn, eval_eq] using this
    clear h
    revert h'; revert s t; decide
  · obtain ⟨f, hf⟩ := htriv
    simp only [BCG.IsTrivialFor, eval_eq] at hf
    have key : ∀ (n : Fin 3) (f), ¬ ∀ s, table s (.inr n) = s f := by decide
    exact key n f hf

theorem fin2_fun_eq (s : Fin 2 → Bool) : s = ![s 0, s 1] := by
  ext i; fin_cases i <;> rfl

/-- The finite core of `two_bits_projection`, on the values at `(1,0)`, `(0,1)`, `(1,1)`. -/
theorem two_bits_values : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Bool,
    (x₁, y₁) ≠ (false, false) → (x₂, y₂) ≠ (false, false) → (x₃, y₃) ≠ (false, false) →
    (x₁, y₁) ≠ (x₂, y₂) → (x₁, y₁) ≠ (x₃, y₃) → (x₂, y₂) ≠ (x₃, y₃) →
    (x₁ = true ∧ x₂ = false ∧ x₃ = true) ∨ (x₁ = false ∧ x₂ = true ∧ x₃ = true) ∨
    (y₁ = true ∧ y₂ = false ∧ y₃ = true) ∨ (y₁ = false ∧ y₂ = true ∧ y₃ = true) := by
  decide

/-- A Boolean fact used below: two functions of two bits that vanish at `0` and separate all
four inputs include a coordinate projection. -/
theorem two_bits_projection (g₁ g₂ : (Fin 2 → Bool) → Bool)
    (h₁ : g₁ (fun _ => false) = false) (h₂ : g₂ (fun _ => false) = false)
    (hsep : ∀ s t, g₁ s = g₁ t → g₂ s = g₂ t → s = t) :
    (∃ f, ∀ s, g₁ s = s f) ∨ (∃ f, ∀ s, g₂ s = s f) := by
  have h00 : (fun _ => false : Fin 2 → Bool) = ![false, false] := fin2_fun_eq _
  rw [h00] at h₁ h₂
  have ne : ∀ a b c d : Bool, (a, b) ≠ (c, d) →
      (g₁ ![a, b], g₂ ![a, b]) ≠ (g₁ ![c, d], g₂ ![c, d]) := by
    intro a b c d hne heq
    apply hne
    have e := hsep _ _ (Prod.ext_iff.1 heq).1 (Prod.ext_iff.1 heq).2
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    rw [e0, e1]
  have n0 : ∀ a b, (a, b) ≠ (false, false) → (g₁ ![a, b], g₂ ![a, b]) ≠ (false, false) := by
    intro a b hab; have := ne a b false false hab; rwa [h₁, h₂] at this
  have proj : ∀ g : (Fin 2 → Bool) → Bool, g ![false, false] = false → ∀ f : Fin 2,
      g ![true, false] = ![true, false] f → g ![false, true] = ![false, true] f →
      g ![true, true] = true → ∀ s, g s = s f := by
    intro g h0 f h10 h01 h11 s
    obtain ⟨a, b, rfl⟩ : ∃ a b, s = ![a, b] := ⟨s 0, s 1, fin2_fun_eq s⟩
    cases a <;> cases b <;> fin_cases f <;> simp_all
  rcases two_bits_values _ _ _ _ _ _ (n0 true false (by decide)) (n0 false true (by decide))
      (n0 true true (by decide)) (ne _ _ _ _ (by decide)) (ne _ _ _ _ (by decide))
      (ne _ _ _ _ (by decide)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨0, proj g₁ h₁ 0 a b c⟩
  · exact Or.inl ⟨1, proj g₁ h₁ 1 a b c⟩
  · exact Or.inr ⟨0, proj g₂ h₂ 0 a b c⟩
  · exact Or.inr ⟨1, proj g₂ h₂ 1 a b c⟩

end TwoFund

/-- TeX `ex:nontrivial-fon-two`, last paragraph: with two fundamental nodes, no set of at most
two nodes is a non-trivial FON set. -/
theorem nontrivialFON_two_fund_needs_three {N : Type*} [Fintype N] (G : BCG (Fin 2) N)
    (O : Set N) (n₁ n₂ : N) (hO : O ⊆ {n₁, n₂}) : ¬ G.IsNonTrivialFON O := by
  classical
  rintro ⟨hfon, hnt⟩
  let g : N → (Fin 2 → Bool) → Bool := fun n s => if n ∈ O then G.eval s (.inr n) else false
  have g0 : ∀ n, g n (fun _ => false) = false := fun n => by
    simp only [g]; split_ifs <;> simp [G.eval_allOff]
  have hsep : ∀ s t, g n₁ s = g n₁ t → g n₂ s = g n₂ t → s = t := by
    intro s t h₁ h₂
    apply hfon
    funext ⟨m, hm⟩
    simp only [BCG.obsOn]
    rcases hO hm with rfl | rfl
    · simpa [g, hm] using h₁
    · simpa [g, hm] using h₂
  have notTrivial : ∀ n, ¬ ∃ f, ∀ s, g n s = s f := by
    rintro n ⟨f, hf⟩
    by_cases hn : n ∈ O
    · exact hnt n hn ⟨f, fun s => by simpa [g, hn] using hf s⟩
    · simpa [g, hn] using hf (fun _ => true)
  rcases TwoFund.two_bits_projection (g n₁) (g n₂) (g0 n₁) (g0 n₂) hsep with h | h
  · exact notTrivial n₁ h
  · exact notTrivial n₂ h

/-! ## Three fundamental nodes, exclusive ors -/

namespace ThreeFund

/-- Nodes: `f₁, f₂, f₃ = inl 0, 1, 2`; `p = inr 0`, `q = inr 1`, `r = inr 2`. -/
abbrev Nd := Node (Fin 3) (Fin 3)

/-- `p = f₁ ⊕ f₂`, `q = f₂ ⊕ f₃`, `r = p ⊕ f₃`: each `u ⊕ v` is the edges `{u} → n` and
`{v} → n`, each blocked by the source of the other. -/
def wires : Fin 3 → List (Wire (Fin 3) (Fin 3))
  | 0 => [({.inl 0}, [{.inl 1}]), ({.inl 1}, [{.inl 0}])]
  | 1 => [({.inl 1}, [{.inl 2}]), ({.inl 2}, [{.inl 1}])]
  | 2 => [({.inr 0}, [{.inl 2}]), ({.inl 2}, [{.inr 0}])]

def rank : Nd → ℕ
  | .inl _ => 0
  | .inr 2 => 2
  | .inr _ => 1

/-- TeX `ex:nontrivial-fon-xor`: the BCG of the example. -/
def G : BCG (Fin 3) (Fin 3) :=
  .ofWires wires rank Set.univ (fun _ => 1) (by decide) (by decide)

def table (s : Signature (Fin 3)) : State (Fin 3) (Fin 3)
  | .inl i => s i
  | .inr 0 => xor (s 0) (s 1)
  | .inr 1 => xor (s 1) (s 2)
  | .inr 2 => xor (xor (s 0) (s 1)) (s 2)

theorem table_consistent (s : Signature (Fin 3)) : G.Consistent (table s) := by
  refine BCG.ofWires_consistent (by decide) ?_
  revert s
  decide

theorem eval_eq (s : Signature (Fin 3)) : G.eval s = table s :=
  G.consistent_unique (G.eval_consistent s).1 (table_consistent s)
    fun f => by rw [G.eval_inl]; rfl

/-- TeX `ex:nontrivial-fon-xor`: `{p, q, r}` is a non-trivial FON set of size `|𝓕| = 3`. -/
theorem nontrivialFON : G.IsNonTrivialFON Set.univ := by
  refine ⟨fun s t h => ?_, fun n _ htriv => ?_⟩
  · have h' : ∀ n : Fin 3, table s (.inr n) = table t (.inr n) := fun n => by
      have := congrFun h ⟨n, trivial⟩
      simpa [BCG.obsOn, eval_eq] using this
    clear h
    revert h'; revert s t; decide
  · obtain ⟨f, hf⟩ := htriv
    simp only [BCG.IsTrivialFor, eval_eq] at hf
    have key : ∀ (n : Fin 3) (f), ¬ ∀ s, table s (.inr n) = s f := by decide
    exact key n f hf

end ThreeFund

/-! ## Exclusive ors for every `|𝓕| ≥ 3` -/

namespace XorFamily

variable (m : ℕ)

/-- Fundamental nodes `f_0, …, f_{m+2}`; non-fundamental nodes `p_i = f_i ⊕ f_{i+1}`
(`i ≤ m+1`, as `inl i`) and `r = p_0 ⊕ f_2` (as `inr ()`). -/
abbrev Nd := Node (Fin (m + 3)) (Fin (m + 2) ⊕ Unit)

/-- The two sources of each exclusive or. -/
def src₁ : Fin (m + 2) ⊕ Unit → Nd m
  | .inl i => .inl i.castSucc
  | .inr () => .inr (.inl 0)

def src₂ : Fin (m + 2) ⊕ Unit → Nd m
  | .inl i => .inl i.succ
  | .inr () => .inl 2

/-- Each exclusive or is an edge from each source, blocked by the other source. -/
def wires (b : Fin (m + 2) ⊕ Unit) : List (Wire (Fin (m + 3)) (Fin (m + 2) ⊕ Unit)) :=
  [({src₁ m b}, [{src₂ m b}]), ({src₂ m b}, [{src₁ m b}])]

def rank : Nd m → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr ()) => 2

theorem rank_src₁ (b) : rank m (src₁ m b) < rank m (.inr b) := by cases b <;> simp [src₁, rank]
theorem rank_src₂ (b) : rank m (src₂ m b) < rank m (.inr b) := by cases b <;> simp [src₂, rank]

theorem castSucc_ne_succ (i : Fin (m + 2)) : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne

theorem two_ne_one : (2 : Fin (m + 3)) ≠ 1 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

theorem two_ne_zero : (2 : Fin (m + 3)) ≠ 0 := by
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]

theorem src_ne (b) : src₁ m b ≠ src₂ m b := by
  cases b with
  | inl i => simp [src₁, src₂, castSucc_ne_succ]
  | inr _ => simp [src₁, src₂]

/-- TeX `ex:nontrivial-fon-xor`: the BCG of exclusive ors with `m + 3` fundamental nodes. -/
def G : BCG (Fin (m + 3)) (Fin (m + 2) ⊕ Unit) :=
  .ofWires (wires m) (rank m) Set.univ (fun _ => 1) (fun b => by simp [wires]) (by
    intro b e he
    have h₁ := rank_src₁ m b
    have h₂ := rank_src₂ m b
    have hne := src_ne m b
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at he
    have valid : ∀ u v : Nd m, u ≠ v → rank m u < rank m (.inr b) → rank m v < rank m (.inr b) →
        Wire.Valid (rank m) b ({u}, [{v}]) := fun u v huv hu hv =>
      ⟨⟨Finset.singleton_nonempty _, fun a ha => Finset.mem_singleton.1 ha ▸ hu⟩, fun K hK => by
        rw [List.mem_singleton.1 hK]
        exact ⟨Finset.singleton_nonempty _, Finset.disjoint_singleton.2 huv.symm,
          fun c hc => Finset.mem_singleton.1 hc ▸ hv⟩⟩
    rcases he with rfl | rfl
    exacts [valid _ _ hne h₁ h₂, valid _ _ hne.symm h₂ h₁])

/-- The intended state: each non-fundamental node is the exclusive or of its sources. -/
def table (s : Signature (Fin (m + 3))) : State (Fin (m + 3)) (Fin (m + 2) ⊕ Unit)
  | .inl i => s i
  | .inr (.inl i) => xor (s i.castSucc) (s i.succ)
  | .inr (.inr ()) => xor (xor (s 0) (s 1)) (s 2)

theorem table_src (s) (b) :
    table m s (.inr b) = xor (table m s (src₁ m b)) (table m s (src₂ m b)) := by
  cases b <;> rfl

theorem table_consistent (s : Signature (Fin (m + 3))) : (G m).Consistent (table m s) := by
  refine BCG.ofWires_consistent (fun b e he e' he' h => ?_) fun b => ?_
  · have hne := src_ne m b
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      simp_all [Finset.singleton_inj, eq_comm]
  · rw [table_src]
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, Finset.mem_singleton, forall_eq]
    cases table m s (src₁ m b) <;> cases table m s (src₂ m b) <;> decide

theorem eval_eq (s : Signature (Fin (m + 3))) : (G m).eval s = table m s :=
  (G m).consistent_unique ((G m).eval_consistent s).1 (table_consistent m s)
    fun f => by rw [(G m).eval_inl]; rfl

theorem xor_cancel : ∀ a b c d : Bool, xor a b = xor c d → a = c → b = d := by decide

/-- TeX `ex:nontrivial-fon-xor`, last sentence: for every `|𝓕| = m + 3 ≥ 3`, the exclusive ors
form a non-trivial FON set of size `|𝓕|`. -/
theorem nontrivialFON :
    (G m).IsNonTrivialFON Set.univ ∧
      Fintype.card (Fin (m + 2) ⊕ Unit) = Fintype.card (Fin (m + 3)) := by
  refine ⟨⟨fun s t h => ?_, fun n _ htriv => ?_⟩, by simp⟩
  · have h' : ∀ b, table m s (.inr b) = table m t (.inr b) := fun b => by
      have := congrFun h ⟨b, trivial⟩
      simpa [BCG.obsOn, eval_eq] using this
    have h1 : xor (s 1) (s 2) = xor (t 1) (t 2) := h' (.inl 1)
    have hr : xor (xor (s 0) (s 1)) (s 2) = xor (xor (t 0) (t 1)) (t 2) := h' (.inr ())
    have h0 : s 0 = t 0 := by
      revert h1 hr; cases s 0 <;> cases s 1 <;> cases s 2 <;> cases t 0 <;> cases t 1 <;>
        cases t 2 <;> decide
    funext i
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih => exact xor_cancel _ _ _ _ (h' (.inl i)) ih
  · obtain ⟨f, hf⟩ := htriv
    simp only [BCG.IsTrivialFor, eval_eq] at hf
    rcases n with i | ⟨⟩
    · by_cases hf₁ : f = i.castSucc
      · have := hf fun j => decide (j = i.succ)
        simp [table, hf₁, castSucc_ne_succ] at this
      · have := hf fun j => decide (j = i.castSucc)
        simp [table, hf₁, (castSucc_ne_succ m i).symm] at this
    · by_cases hf₀ : f = 0
      · have := hf fun j => decide (j = 1)
        simp [table, hf₀, two_ne_one] at this
      · have := hf fun j => decide (j = 0)
        simp [table, hf₀, two_ne_zero] at this

end XorFamily

/-! ## A non-trivial FON set without blocking edges -/

namespace JointThree

set_option maxRecDepth 4000

/-- The three pairs of fundamental nodes. -/
def pair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

/-- `inl i` is the OR of the `i`-th pair (two edges), `inr i` its AND (one joint edge). -/
def wires : Fin 3 ⊕ Fin 3 → List (Wire (Fin 3) (Fin 3 ⊕ Fin 3))
  | .inl i => [({.inl (pair i).1}, []), ({.inl (pair i).2}, [])]
  | .inr i => [({.inl (pair i).1, .inl (pair i).2}, [])]

def rank : Node (Fin 3) (Fin 3 ⊕ Fin 3) → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- TeX `ex:nontrivial-fon-joint`: the BCG of the example. -/
def G : BCG (Fin 3) (Fin 3 ⊕ Fin 3) :=
  .ofWires wires rank Set.univ (fun _ => 1) (by decide) (by decide)

theorem blockingFree : G.BlockingFree := by
  rintro K S (i | i) ⟨e, he, -, hK⟩ <;>
    simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl <;> simp at hK
  · subst he; simp at hK

def table (s : Signature (Fin 3)) : State (Fin 3) (Fin 3 ⊕ Fin 3)
  | .inl i => s i
  | .inr (.inl i) => s (pair i).1 || s (pair i).2
  | .inr (.inr i) => s (pair i).1 && s (pair i).2

theorem table_consistent (s : Signature (Fin 3)) : G.Consistent (table s) := by
  refine BCG.ofWires_consistent (by decide) ?_
  revert s
  decide

theorem eval_eq (s : Signature (Fin 3)) : G.eval s = table s :=
  G.consistent_unique (G.eval_consistent s).1 (table_consistent s)
    fun f => by rw [G.eval_inl]; rfl

/-- TeX `ex:nontrivial-fon-joint`: the three ORs and three ANDs form a non-trivial FON set. -/
theorem nontrivialFON : G.BlockingFree ∧ G.IsNonTrivialFON Set.univ := by
  refine ⟨blockingFree, fun s t h => ?_, fun n _ htriv => ?_⟩
  · have h' : ∀ n, table s (.inr n) = table t (.inr n) := fun n => by
      have := congrFun h ⟨n, trivial⟩
      simpa [BCG.obsOn, eval_eq] using this
    clear h
    revert h'; revert s t; decide
  · obtain ⟨f, hf⟩ := htriv
    simp only [BCG.IsTrivialFor, eval_eq] at hf
    have key : ∀ (n : Fin 3 ⊕ Fin 3) (f), ¬ ∀ s, table s (.inr n) = s f := by decide
    exact key n f hf

end JointThree

end CausalGraphs
