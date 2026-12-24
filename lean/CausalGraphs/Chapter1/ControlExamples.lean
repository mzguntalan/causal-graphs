import CausalGraphs.Chapter1.ControlTools

/-!
# Examples for control equivalence

TeX (`files/chapters/`): `ex:ctrl-not-equiv-fork`, `ex:obs-equiv-xor`, `ex:ctrl-not-equiv-xor`,
`ex:ctrl-equiv-between`, `ex:ctrl-equiv-redundant`, `ex:ctrl-equiv-rule`,
`ex:observations-wiring-three`.

In each example, `eval_G` lists the states of the nodes for every forcing and signature.
-/

namespace CausalGraphs

set_option synthInstance.maxSize 4096

/-- Compute the states of a BCG given by the list `w` of edges, node by node. -/
macro "eval_wires " g:ident w:ident hC:ident ι:ident s:ident : tactic => `(tactic| (
  have h := evalUnder_ofWires (hC := $hC) (by decide) $ι $s
  have hf := BCG.evalUnder_inl _ $ι $s
  simp only [$g:ident] at *
  simp only [Fin.forall_fin_succ, fires, $w:ident] at h hf
  simp_all))

/-! ## A direct cause and a common cause -/

namespace Fork

/-- `f = inl 0`, `a = inr 0`, `b = inr 1`; edges `(f, a)`, `(a, b)`. -/
def wires : Fin 2 → List (Wire (Fin 1) (Fin 2))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 0}, [])]

def wiresRank : Node (Fin 1) (Fin 2) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 2

def G (p : Fin 1 → unitInterval) (C : Set (Fin 2)) : BCG (Fin 1) (Fin 2) :=
  (BCG.ofWires wires wiresRank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

/-- Edges `(f, a)`, `(f, b)`. -/
def wires' : Fin 2 → List (Wire (Fin 1) (Fin 2))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inl 0}, [])]

def wires'Rank : Node (Fin 1) (Fin 2) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 1

def G' (p : Fin 1 → unitInterval) (C : Set (Fin 2)) : BCG (Fin 1) (Fin 2) :=
  (BCG.ofWires wires' wires'Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

variable {p : Fin 1 → unitInterval} {C : Set (Fin 2)}

theorem eval_G (ι : (G p C).Forcing) (s : Signature (Fin 1)) :
    (G p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G p C).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 0).getD (s 0)) := by
  have hC := Set.subset_univ C
  eval_wires G wires hC ι s

theorem eval_G' (ι : (G' p C).Forcing) (s : Signature (Fin 1)) :
    (G' p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G' p C).evalUnder ι s (.inr 1) = (ι.val 1).getD (s 0) := by
  have hC := Set.subset_univ C
  eval_wires G' wires' hC ι s

/-- The nodes `a` and `b` are the same in both BCGs. -/
def same : (G p C).obsv ≃ (G' p C).obsv := Equiv.refl (Set.univ : Set (Fin 2))

/-- TeX `ex:ctrl-not-equiv-fork`: `G ≃_obs G'`. -/
theorem obsEquiv : (G p C).ObsEquiv (G' p C) same := by
  refine obsEquiv_of_signatures (Equiv.refl _) (fun _ => rfl) ?_
  rintro s ⟨n, -⟩
  change (G p C).evalUnder _ s (.inr n) = (G' p C).evalUnder _ s (.inr n)
  fin_cases n <;> simp [eval_G, eval_G', BCG.noForcing]

/-- TeX `ex:ctrl-not-equiv-fork`: `G` and `G'` are not control equivalent. -/
theorem not_ctrlEquiv (hp : 0 < (p 0 : ℝ)) (ha : (0 : Fin 2) ∈ C) :
    ¬ (G p C).CtrlEquiv (G' p C) same := by
  intro h
  obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq
    (h.symm.2 ((G' p C).force 0 false ha) ((G p C).force 0 false ha) fun _ => rfl)
    (s := fun _ => true) (sigWeight_allOn_pos (by simpa [G', BCG.withCtrl, BCG.ofWires] using hp))
  have hb := ht ⟨1, trivial⟩
  change (G' p C).evalUnder _ _ (.inr 1) = (G p C).evalUnder _ t (.inr 1) at hb
  simp [eval_G, eval_G', BCG.force] at hb

end Fork

/-! ## Exchanging fundamental nodes -/

namespace Xor

/-- `a = f₁`, `b = f₂`, `c = f₁ ⊕ f₂`. -/
def wires : Fin 3 → List (Wire (Fin 2) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inl 1}, [])]
  | 2 => [({.inl 0}, [{.inl 1}]), ({.inl 1}, [{.inl 0}])]

def wiresRank : Node (Fin 2) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 1
  | .inr 2 => 1

def G (p : Fin 2 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 2) (Fin 3) :=
  (BCG.ofWires wires wiresRank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

/-- `a = g₁`, `c = g₂`, `b = a ⊕ c`. -/
def wires' : Fin 3 → List (Wire (Fin 2) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 0}, [{.inr 2}]), ({.inr 2}, [{.inr 0}])]
  | 2 => [({.inl 1}, [])]

def wires'Rank : Node (Fin 2) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 1

def G' (p : Fin 2 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 2) (Fin 3) :=
  (BCG.ofWires wires' wires'Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

variable {p : Fin 2 → unitInterval} {C : Set (Fin 3)}

theorem eval_G (ι : (G p C).Forcing) (s : Signature (Fin 2)) :
    (G p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G p C).evalUnder ι s (.inr 1) = (ι.val 1).getD (s 1) ∧
      (G p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (xor (s 0) (s 1)) := by
  have hC := Set.subset_univ C
  eval_wires G wires hC ι s
  cases s 0 <;> cases s 1 <;> simp

theorem eval_G' (ι : (G' p C).Forcing) (s : Signature (Fin 2)) :
    (G' p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G' p C).evalUnder ι s (.inr 1) =
        (ι.val 1).getD (xor ((ι.val 0).getD (s 0)) ((ι.val 2).getD (s 1))) ∧
      (G' p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (s 1) := by
  have hC := Set.subset_univ C
  eval_wires G' wires' hC ι s
  cases (ι.val 0).getD (s 0) <;> cases (ι.val 2).getD (s 1) <;> simp

def same : (G p C).obsv ≃ (G' p C).obsv := Equiv.refl (Set.univ : Set (Fin 3))

/-- The probability `1/2`. -/
noncomputable def half : Fin 2 → unitInterval := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

theorem sigWeight_half (s : Signature (Fin 2)) : sigWeight half s = 1 / 4 := by
  simp only [sigWeight, half, Fin.prod_univ_two]
  split_ifs <;> norm_num

/-- `(f₁, f₂) ↦ (f₁, f₁ ⊕ f₂)`. -/
def shear : Signature (Fin 2) ≃ Signature (Fin 2) :=
  Function.Involutive.toPerm (fun s => ![s 0, xor (s 0) (s 1)]) fun s => by
    funext i; fin_cases i <;> simp

theorem shear_apply (s : Signature (Fin 2)) : shear s = ![s 0, xor (s 0) (s 1)] := rfl

/-- TeX `ex:obs-equiv-xor`: `G ≃_obs G'` if all probabilities are `1/2`. -/
theorem obsEquiv : (G half C).ObsEquiv (G' half C) same := by
  refine obsEquiv_of_signatures shear
    (fun s => (sigWeight_half s).trans (sigWeight_half (shear s)).symm) ?_
  rintro s ⟨n, -⟩
  change (G half C).evalUnder _ s (.inr n) = (G' half C).evalUnder _ (shear s) (.inr n)
  fin_cases n <;> simp [eval_G, eval_G', BCG.noForcing, shear_apply]

/-- TeX `ex:ctrl-not-equiv-xor`. -/
theorem not_ctrlEquiv (ha : (0 : Fin 3) ∈ C) : ¬ (G half C).CtrlEquiv (G' half C) same := by
  intro h
  obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq
    (h.2 ((G half C).force 0 true ha) ((G' half C).force 0 true ha) fun _ => rfl)
    (s := ![false, true]) (by change 0 < sigWeight half _; rw [sigWeight_half]; norm_num)
  have hb := ht ⟨1, trivial⟩
  have hc := ht ⟨2, trivial⟩
  change (G half C).evalUnder _ _ (.inr 1) = (G' half C).evalUnder _ t (.inr 1) at hb
  change (G half C).evalUnder _ _ (.inr 2) = (G' half C).evalUnder _ t (.inr 2) at hc
  simp [eval_G, eval_G', BCG.force] at hb hc
  simp_all

end Xor

/-! ## An unobservable node in between -/

namespace Between

/-- `a = inr 0`, `b = inr 1`; edges `(f, a)`, `(a, b)`. This is the wiring of `Fork.G`. -/
abbrev G (p : Fin 1 → unitInterval) : BCG (Fin 1) (Fin 2) := Fork.G p Set.univ

/-- `m = inr 2`; edges `(f, a)`, `(a, m)`, `(m, b)`. -/
def wires' : Fin 3 → List (Wire (Fin 1) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 2}, [])]
  | 2 => [({.inr 0}, [])]

def rank' : Node (Fin 1) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 3
  | .inr 2 => 2

/-- The observable and controllable nodes `a`, `b`. -/
def ab : Set (Fin 3) := Set.range (Fin.castSucc : Fin 2 → Fin 3)

def G' (p : Fin 1 → unitInterval) : BCG (Fin 1) (Fin 3) :=
  (BCG.ofWires wires' rank' ab p (by decide) (by decide)).withCtrl ab subset_rfl

variable {p : Fin 1 → unitInterval}

theorem eval_G' (ι : (G' p).Forcing) (s : Signature (Fin 1)) :
    (G' p).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G' p).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 0).getD (s 0)) := by
  classical
  have hm : ι.val 2 = none := by
    cases h : ι.val 2 with
    | none => rfl
    | some v =>
      obtain ⟨j, hj⟩ : (2 : Fin 3) ∈ ab := ι.controllable 2 v h
      fin_cases j <;> simp [Fin.ext_iff] at hj
  have h : ∀ n, (G' p).evalUnder ι s (.inr n) = _ :=
    evalUnder_ofWires (w := wires') (obsv := ab) (hC := subset_rfl) (by decide) ι s
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hf := (G' p).evalUnder_inl ι s 0
  change _ = (ι.val 0).getD (decide (fires wires' ((G' p).evalUnder ι s) 0)) at h0
  change _ = (ι.val 1).getD (decide (fires wires' ((G' p).evalUnder ι s) 1)) at h1
  change _ = (ι.val 2).getD (decide (fires wires' ((G' p).evalUnder ι s) 2)) at h2
  simp [fires, wires', hm] at h0 h1 h2
  rw [h0, h1, h2, h0, hf]
  exact ⟨rfl, rfl⟩

noncomputable def same : (G p).obsv ≃ (G' p).obsv :=
  nameEquiv id Fin.castSucc Function.injective_id (Fin.castSucc_injective 2)
    (Set.range_id).symm rfl

/-- TeX `ex:ctrl-equiv-between`: `G ≃_ctrl G'`. -/
theorem ctrlEquiv : (G p).CtrlEquiv (G' p) same := by
  have hs : ∀ (n : Fin 2) (h : n ∈ (G p).obsv), (same (p := p) ⟨n, h⟩ : Fin 3) = n.castSucc :=
    fun n h => nameEquiv_apply (i := id) _ _ _ _ n h
  refine ctrlEquiv_of_eval rfl ?_ ?_
  · rintro ⟨n, hn⟩
    rw [hs]
    exact ⟨fun _ => ⟨n, rfl⟩, fun _ => trivial⟩
  · rintro ι ι' hι s ⟨n, hn⟩
    have hv : ∀ m, ι.val m = ι'.val m.castSucc := fun m => by
      rw [← hs m trivial]; exact hι ⟨m, trivial⟩
    rw [hs]
    have h0 := hv 0
    have h1 := hv 1
    fin_cases n <;> simp_all [Fork.eval_G, eval_G']

end Between

/-! ## An additional joint edge -/

namespace Redundant

/-- `a = inr 0`, `b = inr 1`, `c = inr 2`; edges `(f₁, a)`, `(f₂, c)`, `(a, b)`. -/
def wires : Fin 3 → List (Wire (Fin 2) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 0}, [])]
  | 2 => [({.inl 1}, [])]

def wiresRank : Node (Fin 2) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 1

def G (p : Fin 2 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 2) (Fin 3) :=
  (BCG.ofWires wires wiresRank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

/-- The same edges and `({a, c}, b)`. -/
def wires' : Fin 3 → List (Wire (Fin 2) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 0}, []), ({.inr 0, .inr 2}, [])]
  | 2 => [({.inl 1}, [])]

def wires'Rank : Node (Fin 2) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 1

def G' (p : Fin 2 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 2) (Fin 3) :=
  (BCG.ofWires wires' wires'Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

variable {p : Fin 2 → unitInterval} {C : Set (Fin 3)}

theorem eval_G (ι : (G p C).Forcing) (s : Signature (Fin 2)) :
    (G p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G p C).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 0).getD (s 0)) ∧
      (G p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (s 1) := by
  have hC := Set.subset_univ C
  eval_wires G wires hC ι s

theorem eval_G' (ι : (G' p C).Forcing) (s : Signature (Fin 2)) :
    (G' p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G' p C).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 0).getD (s 0)) ∧
      (G' p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (s 1) := by
  have hC := Set.subset_univ C
  eval_wires G' wires' hC ι s
  cases (ι.val 0).getD (s 0) <;> simp

def same : (G p C).obsv ≃ (G' p C).obsv := Equiv.refl (Set.univ : Set (Fin 3))

/-- TeX `ex:ctrl-equiv-redundant`: `G ≃_ctrl G'`. -/
theorem ctrlEquiv : (G p C).CtrlEquiv (G' p C) same := by
  refine ctrlEquiv_of_eval rfl (fun _ => Iff.rfl) ?_
  rintro ι ι' hι s ⟨n, -⟩
  have hv : ∀ m, ι.val m = ι'.val m := fun m => hι ⟨m, trivial⟩
  change (G p C).evalUnder ι s (.inr n) = (G' p C).evalUnder ι' s (.inr n)
  fin_cases n <;> simp [eval_G, eval_G', hv]

end Redundant

/-! ## Different blocking edges -/

namespace Circle

set_option maxRecDepth 10000

/-- `a, b, c, n = inr 0, 1, 2, 3`; `b` blocks `(a, n)`, `c` blocks `(b, n)`, `a` blocks `(c, n)`. -/
def wires : Fin 4 → List (Wire (Fin 3) (Fin 4))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inl 1}, [])]
  | 2 => [({.inl 2}, [])]
  | 3 => [({.inr 0}, [{.inr 1}]), ({.inr 1}, [{.inr 2}]), ({.inr 2}, [{.inr 0}])]

def wiresRank : Node (Fin 3) (Fin 4) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 1
  | .inr 2 => 1
  | .inr 3 => 2

def G (p : Fin 3 → unitInterval) (C : Set (Fin 4)) : BCG (Fin 3) (Fin 4) :=
  (BCG.ofWires wires wiresRank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

/-- `c` blocks `(a, n)`, `a` blocks `(b, n)`, `b` blocks `(c, n)`. -/
def wires' : Fin 4 → List (Wire (Fin 3) (Fin 4))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inl 1}, [])]
  | 2 => [({.inl 2}, [])]
  | 3 => [({.inr 0}, [{.inr 2}]), ({.inr 1}, [{.inr 0}]), ({.inr 2}, [{.inr 1}])]

def wires'Rank : Node (Fin 3) (Fin 4) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 1
  | .inr 2 => 1
  | .inr 3 => 2

def G' (p : Fin 3 → unitInterval) (C : Set (Fin 4)) : BCG (Fin 3) (Fin 4) :=
  (BCG.ofWires wires' wires'Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

variable {p : Fin 3 → unitInterval} {C : Set (Fin 4)}

theorem eval_G (ι : (G p C).Forcing) (s : Signature (Fin 3)) :
    (G p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G p C).evalUnder ι s (.inr 1) = (ι.val 1).getD (s 1) ∧
      (G p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (s 2) ∧
      (G p C).evalUnder ι s (.inr 3) = (ι.val 3).getD
        ((((ι.val 0).getD (s 0)) || ((ι.val 1).getD (s 1)) || ((ι.val 2).getD (s 2))) &&
        !(((ι.val 0).getD (s 0)) && ((ι.val 1).getD (s 1)) && ((ι.val 2).getD (s 2)))) := by
  have hC := Set.subset_univ C
  eval_wires G wires hC ι s
  cases (ι.val 0).getD (s 0) <;> cases (ι.val 1).getD (s 1) <;>
    cases (ι.val 2).getD (s 2) <;> simp

theorem eval_G' (ι : (G' p C).Forcing) (s : Signature (Fin 3)) :
    (G' p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G' p C).evalUnder ι s (.inr 1) = (ι.val 1).getD (s 1) ∧
      (G' p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (s 2) ∧
      (G' p C).evalUnder ι s (.inr 3) = (ι.val 3).getD
        ((((ι.val 0).getD (s 0)) || ((ι.val 1).getD (s 1)) || ((ι.val 2).getD (s 2))) &&
        !(((ι.val 0).getD (s 0)) && ((ι.val 1).getD (s 1)) && ((ι.val 2).getD (s 2)))) := by
  have hC := Set.subset_univ C
  eval_wires G' wires' hC ι s
  cases (ι.val 0).getD (s 0) <;> cases (ι.val 1).getD (s 1) <;>
    cases (ι.val 2).getD (s 2) <;> simp

def same : (G p C).obsv ≃ (G' p C).obsv := Equiv.refl (Set.univ : Set (Fin 4))

/-- TeX `ex:ctrl-equiv-rule`: `G ≃_ctrl G'`. -/
theorem ctrlEquiv : (G p C).CtrlEquiv (G' p C) same := by
  refine ctrlEquiv_of_eval rfl (fun _ => Iff.rfl) ?_
  rintro ι ι' hι s ⟨n, -⟩
  have hv : ∀ m, ι.val m = ι'.val m := fun m => hι ⟨m, trivial⟩
  change (G p C).evalUnder ι s (.inr n) = (G' p C).evalUnder ι' s (.inr n)
  fin_cases n <;> simp [eval_G, eval_G', hv]

end Circle

/-! ## Three observable nodes -/

namespace Three

/-- `(f, a)`, `(a, b)`, `(b, c)`. -/
def wires₁ : Fin 3 → List (Wire (Fin 1) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 0}, [])]
  | 2 => [({.inr 1}, [])]

def wires₁Rank : Node (Fin 1) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 3

def G₁ (p : Fin 1 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 1) (Fin 3) :=
  (BCG.ofWires wires₁ wires₁Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

/-- `(f, a)`, `(a, b)`, `(a, c)`. -/
def wires₂ : Fin 3 → List (Wire (Fin 1) (Fin 3))
  | 0 => [({.inl 0}, [])]
  | 1 => [({.inr 0}, [])]
  | 2 => [({.inr 0}, [])]

def wires₂Rank : Node (Fin 1) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 1
  | .inr 1 => 2
  | .inr 2 => 2

def G₂ (p : Fin 1 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 1) (Fin 3) :=
  (BCG.ofWires wires₂ wires₂Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

/-- `(f, c)`, `(c, b)`, `(b, a)`. -/
def wires₃ : Fin 3 → List (Wire (Fin 1) (Fin 3))
  | 0 => [({.inr 1}, [])]
  | 1 => [({.inr 2}, [])]
  | 2 => [({.inl 0}, [])]

def wires₃Rank : Node (Fin 1) (Fin 3) → ℕ
  | .inl _ => 0
  | .inr 0 => 3
  | .inr 1 => 2
  | .inr 2 => 1

def G₃ (p : Fin 1 → unitInterval) (C : Set (Fin 3)) : BCG (Fin 1) (Fin 3) :=
  (BCG.ofWires wires₃ wires₃Rank Set.univ p (by decide) (by decide)).withCtrl C (Set.subset_univ _)

variable {p : Fin 1 → unitInterval} {C : Set (Fin 3)}

theorem eval_G₁ (ι : (G₁ p C).Forcing) (s : Signature (Fin 1)) :
    (G₁ p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G₁ p C).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 0).getD (s 0)) ∧
      (G₁ p C).evalUnder ι s (.inr 2) =
        (ι.val 2).getD ((ι.val 1).getD ((ι.val 0).getD (s 0))) := by
  have hC := Set.subset_univ C
  eval_wires G₁ wires₁ hC ι s

theorem eval_G₂ (ι : (G₂ p C).Forcing) (s : Signature (Fin 1)) :
    (G₂ p C).evalUnder ι s (.inr 0) = (ι.val 0).getD (s 0) ∧
      (G₂ p C).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 0).getD (s 0)) ∧
      (G₂ p C).evalUnder ι s (.inr 2) = (ι.val 2).getD ((ι.val 0).getD (s 0)) := by
  have hC := Set.subset_univ C
  eval_wires G₂ wires₂ hC ι s

theorem eval_G₃ (ι : (G₃ p C).Forcing) (s : Signature (Fin 1)) :
    (G₃ p C).evalUnder ι s (.inr 0) =
        (ι.val 0).getD ((ι.val 1).getD ((ι.val 2).getD (s 0))) ∧
      (G₃ p C).evalUnder ι s (.inr 1) = (ι.val 1).getD ((ι.val 2).getD (s 0)) ∧
      (G₃ p C).evalUnder ι s (.inr 2) = (ι.val 2).getD (s 0) := by
  have hC := Set.subset_univ C
  eval_wires G₃ wires₃ hC ι s

def abc : Set (Fin 3) := Set.univ

/-- TeX `ex:observations-wiring-three`: the three BCGs are observationally equivalent. -/
theorem obsEquiv : (G₁ p C).ObsEquiv (G₂ p C) (Equiv.refl abc) ∧
    (G₁ p C).ObsEquiv (G₃ p C) (Equiv.refl abc) := by
  constructor
  · refine obsEquiv_of_signatures (Equiv.refl _) (fun _ => rfl) ?_
    rintro s ⟨n, -⟩
    change (G₁ p C).evalUnder _ s (.inr n) = (G₂ p C).evalUnder _ s (.inr n)
    fin_cases n <;> simp [eval_G₁, eval_G₂, BCG.noForcing]
  · refine obsEquiv_of_signatures (Equiv.refl _) (fun _ => rfl) ?_
    rintro s ⟨n, -⟩
    change (G₁ p C).evalUnder _ s (.inr n) = (G₃ p C).evalUnder _ s (.inr n)
    fin_cases n <;> simp [eval_G₁, eval_G₃, BCG.noForcing]

/-- Forcing `a` OFF does not distinguish `G₁` from `G₂`. -/
theorem force_a_same (ha : (0 : Fin 3) ∈ C) (o : abc → Bool) :
    (G₁ p C).obsProbUnder ((G₁ p C).force 0 false ha) o =
      (G₂ p C).obsProbUnder ((G₂ p C).force 0 false ha) o := by
  refine obsProbUnder_eq_of_signatures (G := G₁ p C) (G' := G₂ p C) (e := Equiv.refl abc)
    (Equiv.refl _) (fun _ => rfl) ?_ o
  rintro s ⟨n, -⟩
  change (G₁ p C).evalUnder _ s (.inr n) = (G₂ p C).evalUnder _ s (.inr n)
  fin_cases n <;> simp [eval_G₁, eval_G₂, BCG.force]

/-- Forcing `a` OFF distinguishes `G₃` from `G₁` and `G₂`. -/
theorem force_a_distinguishes (hp : 0 < (p 0 : ℝ)) (ha : (0 : Fin 3) ∈ C) :
    (G₃ p C).obsProbUnder ((G₃ p C).force 0 false ha) ≠
        (G₁ p C).obsProbUnder ((G₁ p C).force 0 false ha) ∧
      (G₃ p C).obsProbUnder ((G₃ p C).force 0 false ha) ≠
        (G₂ p C).obsProbUnder ((G₂ p C).force 0 false ha) := by
  have hs : 0 < sigWeight p fun _ => true := sigWeight_allOn_pos (by simpa using hp)
  constructor <;> intro h
  · obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq (G := G₃ p C) (G' := G₁ p C)
      (e := Equiv.refl abc) (congrFun h) hs
    have hb := ht ⟨1, trivial⟩
    change (G₃ p C).evalUnder _ _ (.inr 1) = (G₁ p C).evalUnder _ t (.inr 1) at hb
    simp [eval_G₁, eval_G₃, BCG.force] at hb
  · obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq (G := G₃ p C) (G' := G₂ p C)
      (e := Equiv.refl abc) (congrFun h) hs
    have hb := ht ⟨1, trivial⟩
    change (G₃ p C).evalUnder _ _ (.inr 1) = (G₂ p C).evalUnder _ t (.inr 1) at hb
    simp [eval_G₂, eval_G₃, BCG.force] at hb

/-- Forcing `b` OFF distinguishes all three. -/
theorem force_b_distinguishes (hp : 0 < (p 0 : ℝ)) (hb : (1 : Fin 3) ∈ C) :
    (G₂ p C).obsProbUnder ((G₂ p C).force 1 false hb) ≠
        (G₁ p C).obsProbUnder ((G₁ p C).force 1 false hb) ∧
      (G₃ p C).obsProbUnder ((G₃ p C).force 1 false hb) ≠
        (G₁ p C).obsProbUnder ((G₁ p C).force 1 false hb) ∧
      (G₂ p C).obsProbUnder ((G₂ p C).force 1 false hb) ≠
        (G₃ p C).obsProbUnder ((G₃ p C).force 1 false hb) := by
  have hs : 0 < sigWeight p fun _ => true := sigWeight_allOn_pos (by simpa using hp)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq (G := G₂ p C) (G' := G₁ p C)
      (e := Equiv.refl abc) (congrFun h) hs
    have hc := ht ⟨2, trivial⟩
    change (G₂ p C).evalUnder _ _ (.inr 2) = (G₁ p C).evalUnder _ t (.inr 2) at hc
    simp [eval_G₁, eval_G₂, BCG.force] at hc
  · obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq (G := G₃ p C) (G' := G₁ p C)
      (e := Equiv.refl abc) (congrFun h) hs
    have hc := ht ⟨2, trivial⟩
    change (G₃ p C).evalUnder _ _ (.inr 2) = (G₁ p C).evalUnder _ t (.inr 2) at hc
    simp [eval_G₁, eval_G₃, BCG.force] at hc
  · obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq (G := G₂ p C) (G' := G₃ p C)
      (e := Equiv.refl abc) (congrFun h) hs
    have ha := ht ⟨0, trivial⟩
    change (G₂ p C).evalUnder _ _ (.inr 0) = (G₃ p C).evalUnder _ t (.inr 0) at ha
    simp [eval_G₂, eval_G₃, BCG.force] at ha

/-- BCGs with the same wiring on `{a, b, c}` have the same edges between these nodes. -/
theorem edge_of_wiringOn_eq {G G' : BCG (Fin 1) (Fin 3)}
    (h : G.wiringOn (Set.range Sum.inr) = G'.wiringOn (Set.range Sum.inr)) {n b : Fin 3}
    (he : G.edge {.inr n} b) : G'.edge {.inr n} b := by
  have h1 := congrFun (congrFun (congrArg Prod.fst h) {.inr n}) b
  exact (h1.mp ⟨he, by simp, ⟨b, rfl⟩⟩).1

/-- The wirings on `{a, b, c}` are pairwise different. -/
theorem wiringOn_ne :
    (G₁ p C).wiringOn (Set.range Sum.inr) ≠ (G₂ p C).wiringOn (Set.range Sum.inr) ∧
      (G₁ p C).wiringOn (Set.range Sum.inr) ≠ (G₃ p C).wiringOn (Set.range Sum.inr) ∧
      (G₂ p C).wiringOn (Set.range Sum.inr) ≠ (G₃ p C).wiringOn (Set.range Sum.inr) := by
  have e₂ : (G₂ p C).edge {.inr 0} 2 := ⟨({.inr 0}, []), by decide, rfl⟩
  have e₁ : (G₁ p C).edge {.inr 0} 1 := ⟨({.inr 0}, []), by decide, rfl⟩
  have e₂' : (G₂ p C).edge {.inr 0} 1 := ⟨({.inr 0}, []), by decide, rfl⟩
  have n₁ : ¬ (G₁ p C).edge {.inr 0} 2 := by
    rintro ⟨e, he, h⟩; revert h; revert he; revert e; decide
  have n₃ : ¬ (G₃ p C).edge {.inr 0} 1 := by
    rintro ⟨e, he, h⟩; revert h; revert he; revert e; decide
  exact ⟨fun h => n₁ (edge_of_wiringOn_eq h.symm e₂), fun h => n₃ (edge_of_wiringOn_eq h e₁),
    fun h => n₃ (edge_of_wiringOn_eq h e₂')⟩

end Three

end CausalGraphs
