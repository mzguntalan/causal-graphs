import CausalGraphs.Chapter1.FON

/-!
# Existence of non-trivial FON sets

TeX (`files/chapters/c1 binary causal graphs.tex`): `lem:all-off`, `lem:inhibitor-free-or`,
`prop:nontrivial-fon-test`, `thm:inhibitor-free-no-nontrivial`, `thm:single-fundamental`.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- TeX `lem:all-off`: if every fundamental node is OFF, every node is OFF. -/
theorem BCG.eval_allOff (G : BCG F N) (v : Node F N) : G.eval (fun _ => false) v = false := by
  induction v using G.dep_wf.induction with
  | _ v IH =>
    cases v with
    | inl f => exact G.eval_inl _ f
    | inr n =>
      by_contra h
      obtain ⟨a, he, ha, -⟩ := (G.eval_inr _ n).1 (Bool.not_eq_false _ ▸ h)
      exact absurd ha (by rw [IH a (Or.inl he)]; simp)

/-- No inhibitor edges. -/
def BCG.InhibitorFree (G : BCG F N) : Prop := ∀ c a b, ¬ G.inhib c a b

/-- `g` is a fundamental ancestor of `v` (or `v` itself). -/
def BCG.FundAnc (G : BCG F N) (g : F) (v : Node F N) : Prop :=
  Relation.ReflTransGen (dep G.edge G.inhib) (.inl g) v

/-- TeX `lem:inhibitor-free-or`: without inhibitors, a node is ON iff one of its fundamental
ancestors is ON. -/
theorem BCG.eval_inhibitorFree (G : BCG F N) (hI : G.InhibitorFree) (s : Signature F)
    (v : Node F N) : G.eval s v = true ↔ ∃ g, G.FundAnc g v ∧ s g = true := by
  induction v using G.dep_wf.induction with
  | _ v IH =>
    cases v with
    | inl f =>
      rw [G.eval_inl]
      constructor
      · intro h; exact ⟨f, .refl, h⟩
      · rintro ⟨g, hg, hs⟩
        cases Relation.ReflTransGen.cases_tail hg with
        | inl h => cases h; exact hs
        | inr h => obtain ⟨b, -, hb⟩ := h; cases b <;> exact hb.elim
    | inr n =>
      rw [G.eval_inr]
      constructor
      · rintro ⟨a, he, ha, -⟩
        obtain ⟨g, hg, hs⟩ := (IH a (Or.inl he)).1 ha
        exact ⟨g, hg.tail (Or.inl he), hs⟩
      · rintro ⟨g, hg, hs⟩
        rcases Relation.ReflTransGen.cases_tail hg with h | ⟨b, hgb, hb⟩
        · cases h
        · have he : G.edge b n := hb.resolve_right fun ⟨a', hi⟩ => hI _ _ _ hi
          exact ⟨b, he, (IH b (Or.inl he)).2 ⟨g, hgb, hs⟩, fun c hc => (hI _ _ _ hc).elim⟩

/-- TeX `prop:nontrivial-fon-test`: a non-trivial FON set exists iff the set of all non-trivial
nodes is a FON set. -/
theorem nontrivialFON_exists_iff (G : BCG F N) :
    (∃ O, G.IsNonTrivialFON O) ↔ G.IsFON {n | ¬ G.IsTrivial n} := by
  constructor
  · rintro ⟨O, hO, hnt⟩
    exact BCG.Determines.mono G (fun n hn => hnt n hn) hO
  · intro h
    exact ⟨_, h, fun _ hn => hn⟩

/-- Every node has a fundamental ancestor (or is fundamental). -/
theorem BCG.exists_fundAnc (G : BCG F N) (v : Node F N) : ∃ g, G.FundAnc g v := by
  induction v using G.dep_wf.induction with
  | _ v IH =>
    cases v with
    | inl g => exact ⟨g, .refl⟩
    | inr n =>
      obtain ⟨a, ha⟩ := G.has_parent n
      obtain ⟨g, hg⟩ := IH a (Or.inl ha)
      exact ⟨g, hg.tail (Or.inl ha)⟩

/-- TeX `thm:inhibitor-free-no-nontrivial`: without inhibitors, every FON set contains a trivial
node for every fundamental node. -/
theorem inhibitorFree_fon_has_trivial (G : BCG F N) (hI : G.InhibitorFree) {O : Set N}
    (hO : G.IsFON O) (f : F) : ∃ n ∈ O, G.IsTrivialFor n f := by
  classical
  let s : Signature F := fun g => decide (g ≠ f)
  let t : Signature F := fun _ => true
  have hst : s ≠ t := fun h => by simpa [s, t] using congrFun h f
  obtain ⟨⟨n, hn⟩, hdiff⟩ : ∃ n : O, G.eval s (.inr n) ≠ G.eval t (.inr n) := by
    by_contra hc
    push_neg at hc
    exact hst (hO (funext hc))
  -- under `t` every node is ON
  obtain ⟨g₀, hg₀⟩ := G.exists_fundAnc (.inr n)
  have ht : G.eval t (.inr n) = true := (G.eval_inhibitorFree hI t _).2 ⟨g₀, hg₀, rfl⟩
  have hs : G.eval s (.inr n) = false := by
    cases h : G.eval s (.inr n) <;> simp_all
  -- so every fundamental ancestor of `n` is `f`
  have hanc : ∀ g, G.FundAnc g (.inr n) → g = f := by
    intro g hg
    by_contra hne
    have := (G.eval_inhibitorFree hI s _).2 ⟨g, hg, by simp [s, hne]⟩
    simp_all
  refine ⟨n, hn, fun u => ?_⟩
  have hf : G.FundAnc f (.inr n) := hanc g₀ hg₀ ▸ hg₀
  cases hu : u f with
  | true => exact (G.eval_inhibitorFree hI u _).2 ⟨f, hf, hu⟩
  | false =>
    by_contra h
    obtain ⟨g, hg, hug⟩ := (G.eval_inhibitorFree hI u _).1 (Bool.not_eq_false _ ▸ h)
    rw [hanc g hg] at hug
    simp_all

/-- TeX `thm:inhibitor-free-no-nontrivial`: hence no non-trivial FON set (if `𝓕 ≠ ∅`). -/
theorem inhibitorFree_no_nontrivialFON (G : BCG F N) [Nonempty F] (hI : G.InhibitorFree)
    (O : Set N) : ¬ G.IsNonTrivialFON O := by
  rintro ⟨hO, hnt⟩
  obtain ⟨n, hn, htriv⟩ := inhibitorFree_fon_has_trivial G hI hO (Classical.arbitrary F)
  exact hnt n hn ⟨_, htriv⟩

/-- TeX `thm:single-fundamental`: with exactly one fundamental node, every FON set contains a
trivial node, so there is no non-trivial FON set. -/
theorem single_fundamental_no_nontrivialFON (G : BCG F N) [Unique F] (O : Set N) :
    ¬ G.IsNonTrivialFON O := by
  rintro ⟨hO, hnt⟩
  let off : Signature F := fun _ => false
  let on : Signature F := fun _ => true
  have hne : off ≠ on := fun h => by simpa [off, on] using congrFun h default
  obtain ⟨⟨n, hn⟩, hdiff⟩ : ∃ n : O, G.eval off (.inr n) ≠ G.eval on (.inr n) := by
    by_contra hc
    push_neg at hc
    exact hne (hO (funext hc))
  have hoff : G.eval off (.inr n) = false := G.eval_allOff _
  have hon : G.eval on (.inr n) = true := by
    cases h : G.eval on (.inr n) <;> simp_all
  refine hnt n hn ⟨default, fun u => ?_⟩
  have hu : u = fun _ => u default := funext fun g => by rw [Subsingleton.elim g default]
  cases h : u default with
  | true => rw [hu, h]; exact hon
  | false => rw [hu, h]; exact hoff

end CausalGraphs
