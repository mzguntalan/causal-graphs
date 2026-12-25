import CausalGraphs.Chapter1.Control

/-! Chapter 2, Surgery and Compatibility. Keep the ambient node names throughout.
A part uses only coordinates in W. Events on a part ignore the other coordinates,
so summing over ambient signatures marginalizes the unused fundamental nodes. -/

namespace CausalGraphs.BCG
open Finset Classical
noncomputable section
variable {F N : Type*} [Fintype F] [Fintype N]
  (G H : BCG F N) (W : Set (Node F N))

def incident (S : Finset (Node F N)) (b : N) : Set (Node F N) :=
  insert (.inr b) (S : Set _)

def crosses (T : Set (Node F N)) : Prop :=
  (∃ a ∈ T, a ∈ W) ∧ ¬ T ⊆ W

/-- def:c2-part. Internal edges and blockers are selected by support inclusion. -/
def Part : Prop :=
  ∀ b, Sum.inr b ∈ W → ∃ S, G.edge S b ∧ incident S b ⊆ W

/-- One step from a source of an internal causal edge to its target. -/
def internalStep (u v : Node F N) : Prop :=
  ∃ S b, G.edge S b ∧ incident S b ⊆ W ∧ u ∈ S ∧ v = .inr b

/-- lem:c2-part-ancestor -/
theorem partAncestor (h : G.Part W) (n : N) (hn : Sum.inr n ∈ W) :
    ∃ f : F, Sum.inl f ∈ W ∧
      Relation.TransGen (G.internalStep W) (.inl f) (.inr n) := by
  have aux : ∀ v ∈ W, ∀ b : N, v = Sum.inr b →
      ∃ f : F, Sum.inl f ∈ W ∧ Relation.TransGen (G.internalStep W) (.inl f) v := by
    intro v
    induction v using G.dep_wf.induction with
    | _ v ih =>
      rintro hv b rfl
      obtain ⟨S, he, hs⟩ := h b hv
      obtain ⟨u, hu⟩ := G.edge_nonempty S b he
      have hw := hs (show u ∈ incident S b from .inr hu)
      have step : G.internalStep W u (.inr b) := ⟨S, b, he, hs, hu, rfl⟩
      cases u with
      | inl f => exact ⟨f, hw, .single step⟩
      | inr m =>
        obtain ⟨f, hf, path⟩ := ih (.inr m) (.inl ⟨S, he, hu⟩) hw m rfl
        exact ⟨f, hf, path.tail step⟩
  exact aux _ hn n rfl

/-- lem:c2-part-ancestor, nonempty case. -/
theorem partFundamental (h : G.Part W) (hw : W.Nonempty) : ∃ f : F, Sum.inl f ∈ W := by
  obtain ⟨f | n, hv⟩ := hw
  · exact ⟨f, hv⟩
  · obtain ⟨f, hf, _⟩ := G.partAncestor W h n hv
    exact ⟨f, hf⟩

def supports (T : Set (Node F N)) : Prop :=
  (∃ S b, G.edge S b ∧ T = incident S b) ∨
  ∃ K S b, G.block K S b ∧ T = incident S b ∪ (K : Set _)

/-- def:c2-boundary -/
def boundary : Set (Node F N) := {v | ∃ T, G.supports T ∧ crosses W T ∧ v ∈ T}

def inner := W ∩ G.boundary W
def outer := G.boundary W \ W
def interior := W \ G.boundary W

theorem parentsInside {b : N} (hb : Sum.inr b ∈ G.interior W)
    (u : Node F N) (hu : dep G.edge G.block u (.inr b)) : u ∈ W := by
  have aux : ∀ T, G.supports T → Sum.inr b ∈ T → u ∈ T → u ∈ W := by
    intro T ht hbt hut
    by_contra h
    exact hb.2 ⟨T, ht, ⟨⟨_, hbt, hb.1⟩, fun sub => h (sub hut)⟩, hbt⟩
  rcases hu with ⟨S, he, h⟩ | ⟨K, S, he, h⟩
  · exact aux _ (.inl ⟨S, b, he, rfl⟩) (.inl rfl) (.inr h)
  · exact aux _ (.inr ⟨K, S, b, he, rfl⟩) (.inl (.inl rfl)) (.inr h)

/-- lem:c2-interior. Uniqueness given the inner boundary and restricted data. -/
theorem statesInterior (i j : G.Forcing) (s t : Signature F)
    (hf : ∀ f, Sum.inl f ∈ W → s f = t f)
    (hi : ∀ n, Sum.inr n ∈ W → i.val n = j.val n)
    (hb : Set.EqOn (G.evalUnder i s) (G.evalUnder j t) (G.inner W)) :
    Set.EqOn (G.evalUnder i s) (G.evalUnder j t) (G.interior W) := by
  intro v hv
  induction v using G.dep_wf.induction with
  | _ v ih =>
    cases v with
    | inl f => rw [evalUnder_inl, evalUnder_inl, hf f hv.1]
    | inr b =>
      have hx := (G.evalUnder_consistent i s).1 b
      have hy := (G.evalUnder_consistent j t).1 b
      rw [hi b hv.1] at hx
      cases h : j.val b with
      | some z => simp only [h] at hx hy; exact hx.trans hy.symm
      | none =>
        simp only [h] at hx hy
        rw [Bool.eq_iff_iff, hx, hy]
        refine exists_congr fun S => G.active_congr (fun u hu => ?_) S
        have hw := G.parentsInside W hv u hu
        by_cases h : u ∈ G.boundary W
        · exact hb ⟨hw, h⟩
        · exact ih u hu ⟨hw, h⟩

/-- def:c2-surgery. Relational form: H is the result, its restriction the
replacement. H being a BCG enforces acyclicity and existence of blocker targets. -/
structure Surgery : Prop where
  before : G.Part W
  after : H.Part W
  obs : G.obsv = H.obsv
  control : G.ctrl = H.ctrl
  prob : G.p = H.p
  edges : ∀ S b, ¬ incident S b ⊆ W → (G.edge S b ↔ H.edge S b)
  blocks : ∀ (K : Finset (Node F N)) S b, ¬ (incident S b ∪ (K : Set _)) ⊆ W →
    (G.block K S b ↔ H.block K S b)

/-- def:c2-fundamental-part -/
def FundamentalPart : Prop := G.Part W ∧ ∀ f : F, Sum.inl f ∈ W

/-- def:c2-full-replacement -/
def FullReplacement : Prop := G.Surgery H W ∧ G.FundamentalPart W

/-- lem:c2-exterior. Even the two signatures may differ. -/
theorem statesExterior (r : G.FullReplacement H W) (i : G.Forcing) (j : H.Forcing)
    (s t : Signature F) (hi : ∀ n, Sum.inr n ∉ W → i.val n = j.val n)
    (hb : Set.EqOn (G.evalUnder i s) (H.evalUnder j t) (G.inner W)) :
    Set.EqOn (G.evalUnder i s) (H.evalUnder j t) Wᶜ := by
  intro v hv
  induction v using G.dep_wf.induction with
  | _ v ih =>
    cases v with
    | inl f => exact (hv (r.2.2 f)).elim
    | inr b =>
      have agree : ∀ u, dep G.edge G.block u (.inr b) →
          G.evalUnder i s u = H.evalUnder j t u := by
        intro u hu
        by_cases hw : u ∈ W
        · apply hb
          refine ⟨hw, ?_⟩
          rcases hu with ⟨S, he, ha⟩ | ⟨K, S, he, ha⟩
          · exact ⟨_, .inl ⟨S, b, he, rfl⟩,
              ⟨⟨u, .inr ha, hw⟩, fun sub => hv (sub (.inl rfl))⟩, .inr ha⟩
          · exact ⟨_, .inr ⟨K, S, b, he, rfl⟩,
              ⟨⟨u, .inr ha, hw⟩, fun sub => hv (sub (.inl (.inl rfl)))⟩, .inr ha⟩
        · exact ih u hu hw
      have hx := (G.evalUnder_consistent i s).1 b
      have hy := (H.evalUnder_consistent j t).1 b
      rw [hi b hv] at hx
      cases h : j.val b with
      | some z => simp only [h] at hx hy; exact hx.trans hy.symm
      | none =>
        simp only [h] at hx hy
        rw [Bool.eq_iff_iff, hx, hy]
        refine exists_congr fun S => (G.active_congr agree S).trans ?_
        refine and_congr (r.1.edges S b (fun sub => hv (sub (.inl rfl))))
          (and_congr_right fun _ => forall_congr' fun K => ?_)
        rw [r.1.blocks K S b (fun sub => hv (sub (.inl (.inl rfl))))]

variable [DecidableEq F]

/-- def:c2-cosmetic -/
def Cosmetic (r : G.Surgery H W) : Prop :=
  G.CtrlEquiv H (Equiv.subtypeEquivRight (fun n => Set.ext_iff.mp r.obs n))

def visible : Set (Node F N) := Wᶜ ∪ Sum.inr '' G.obsv

def onAt (x : State F N) (S : Finset (Node F N)) := ∀ a ∈ S, x a = true

def localOn (x : State F N) (b : N) : Prop :=
  ∃ S, incident S b ⊆ W ∧ G.edge S b ∧ onAt x S ∧
    ∀ K, G.block K S b → (K : Set _) ⊆ W → ∃ c ∈ K, x c = false

def rule (v : Option Bool) (x : Bool) (p : Prop) : Prop :=
  match v with
  | some a => x = a
  | none => x = true ↔ p

def localEvent (i : N → Option Bool) (z : State F N) (s : Signature F) : Prop :=
  ∃ x : State F N, Set.EqOn x z (G.visible W) ∧
    (∀ f, Sum.inl f ∈ W → x (.inl f) = s f) ∧
    ∀ b, Sum.inr b ∈ W → rule (i b) (x (.inr b)) (G.localOn W x b)

/-- Control equivalence of the two restrictions. Outside coordinates of z only
fix the unused entries of the witness x. They do not occur in the internal rules. -/
def PartEquiv : Prop :=
  ∀ i : N → Option Bool, (∀ b v, i b = some v → Sum.inr b ∈ W ∧ b ∈ G.ctrl) →
    ∀ z, sigProb G.p (G.localEvent W i z) = sigProb H.p (H.localEvent W i z)

structure Interface : Prop where
  noBlock : ∀ K S b, G.block K S b → ¬ crosses W (incident S b ∪ (K : Set _))
  sources : ∀ S b, G.edge S b → crosses W (incident S b) →
    ∀ a ∈ S, a ∈ G.visible W
  targets : ∀ S b, G.edge S b → crosses W (incident S b) →
    Sum.inr b ∈ W → b ∈ G.ctrl

def push (z : State F N) (b : N) : Prop :=
  ∃ S, ¬ incident S b ⊆ W ∧ G.edge S b ∧ onAt z S

def induced (i : N → Option Bool) (z : State F N) (b : N) : Option Bool :=
  if Sum.inr b ∈ W then (i b).or (if G.push W z b then some true else none) else none

def outside (i : N → Option Bool) (z : State F N) (s : Signature F) : Prop :=
  (∀ f, Sum.inl f ∉ W → z (.inl f) = s f) ∧
  ∀ b, Sum.inr b ∉ W → rule (i b) (z (.inr b)) (∃ S, G.active z S b)

omit [DecidableEq F] in
theorem splitOn (h : G.Interface W) {x z : State F N} (hz : Set.EqOn x z (G.visible W))
    (b : N) (hb : Sum.inr b ∈ W) :
    (∃ S, G.active x S b) ↔ G.localOn W x b ∨ G.push W z b := by
  have mem : ∀ S, ∃ a ∈ incident S b, a ∈ W := fun _ => ⟨_, .inl rfl, hb⟩
  have sub : ∀ K S, G.block K S b → incident S b ∪ (K : Set _) ⊆ W :=
    fun K S hk => by
      by_contra hn
      exact h.noBlock K S b hk ⟨⟨_, .inl (.inl rfl), hb⟩, hn⟩
  constructor
  · rintro ⟨S, he, ha, hk⟩
    by_cases hs : incident S b ⊆ W
    · exact .inl ⟨S, hs, he, ha, fun K e _ => hk K e⟩
    · exact .inr ⟨S, hs, he, fun a m =>
        (hz (h.sources S b he ⟨mem S, hs⟩ a m)).symm.trans (ha a m)⟩
  · rintro (⟨S, _, he, ha, hk⟩ | ⟨S, hs, he, ha⟩)
    · exact ⟨S, he, ha, fun K e => hk K e (fun _ m => sub K S e (.inr m))⟩
    · exact ⟨S, he, fun a m => (hz (h.sources S b he ⟨mem S, hs⟩ a m)).trans (ha a m),
        fun K e => (hs (fun _ m => sub K S e (.inl m))).elim⟩

omit [DecidableEq F] in
theorem outsideOn (h : G.Interface W) {x z : State F N} (hz : Set.EqOn x z (G.visible W))
    (b : N) (hb : Sum.inr b ∉ W) (S : Finset (Node F N)) :
    G.active x S b ↔ G.active z S b := by
  apply G.active_congr
  rintro a (⟨T, he, ha⟩ | ⟨K, T, he, ha⟩)
  · by_cases hw : a ∈ W
    · exact hz (h.sources T b he ⟨⟨a, .inr ha, hw⟩, fun sub => hb (sub (.inl rfl))⟩ a ha)
    · exact hz (.inl hw)
  · exact hz (.inl fun hw => h.noBlock K T b he
      ⟨⟨a, .inr ha, hw⟩, fun sub => hb (sub (.inl (.inl rfl)))⟩)

omit [DecidableEq F] in
theorem splitEvent (h : G.Interface W) (i : G.Forcing) (z : State F N) (s : Signature F) :
    Set.EqOn (G.evalUnder i s) z (G.visible W) ↔
    G.localEvent W (G.induced W i.val z) z s ∧ G.outside W i.val z s := by
  have aux : ∀ x : State F N, Set.EqOn x z (G.visible W) → ∀ b,
      rule (i.val b) (x (.inr b)) (∃ S, G.active x S b) ↔
      if Sum.inr b ∈ W then rule (G.induced W i.val z b) (x (.inr b)) (G.localOn W x b)
      else rule (i.val b) (z (.inr b)) (∃ S, G.active z S b) := by
    intro x hx b
    by_cases hb : Sum.inr b ∈ W
    · rw [ite_eq_left hb, G.splitOn W h hx b hb]
      cases e : i.val b <;> by_cases hp : G.push W z b <;>
        simp [induced, hb, e, hp, rule, Option.or]
    · rw [ite_eq_right hb, hx (show Sum.inr b ∈ G.visible W from .inl hb),
        show (∃ S, G.active x S b) ↔ _ from exists_congr (G.outsideOn W h hx b hb)]
  constructor
  · intro hz
    obtain ⟨hc, he⟩ := G.evalUnder_consistent i s
    have step := fun b => (aux _ hz b).mp (by
      have e := hc b
      cases v : i.val b <;> simp only [v, rule] at e ⊢ <;> exact e)
    exact ⟨⟨_, hz, fun f _ => he f, fun b hb => by simpa only [ite_eq_left hb] using step b⟩,
      fun f hf => (hz (.inl hf)).symm.trans (he f),
      fun b hb => by simpa only [ite_eq_right hb] using step b⟩
  · rintro ⟨⟨x, hx, hf, hi⟩, ho, hu⟩
    have hc : G.ConsistentUnder i x := by
      intro b
      have e := (aux x hx b).mpr (by split; exact hi b ‹_›; exact hu b ‹_›)
      cases v : i.val b <;> simp only [v, rule] at e ⊢ <;> exact e
    have he : Extends x s := by
      intro f
      by_cases m : Sum.inl f ∈ W
      · exact hf f m
      · exact (hx (.inl m)).trans (ho f m)
    rw [G.consistentUnder_unique (G.evalUnder_consistent i s).1 hc
      (fun f => (G.evalUnder_inl i s f).trans (he f).symm)]
    exact hx

namespace Surgery
open Finset
private def swapOutside (D : Set F) [DecidablePred (· ∈ D)] (q : Signature F × Signature F) :
    Signature F × Signature F :=
  (fun f => if f ∈ D then q.1 f else q.2 f, fun f => if f ∈ D then q.2 f else q.1 f)

omit [Fintype F] [DecidableEq F] in
private theorem swapOutside_involutive (D : Set F) [DecidablePred (· ∈ D)] :
    Function.Involutive (swapOutside D) := by
  rintro ⟨s, t⟩
  ext f <;> by_cases h : f ∈ D <;> simp [swapOutside, h]

omit [DecidableEq F] in
private theorem sigWeight_swapOutside (p : F → unitInterval) (D : Set F) [DecidablePred (· ∈ D)]
    (q : Signature F × Signature F) :
    sigWeight p (swapOutside D q).1 * sigWeight p (swapOutside D q).2 =
      sigWeight p q.1 * sigWeight p q.2 := by
  simp only [sigWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun f _ => ?_
  by_cases h : f ∈ D <;> simp [swapOutside, h, mul_comm]


private theorem independent (p : F → unitInterval) (D : Set F) (A B : Signature F → Prop)
    (ha : ∀ s t, Set.EqOn s t D → (A s ↔ A t))
    (hb : ∀ s t, Set.EqOn s t Dᶜ → (B s ↔ B t)) :
    sigProb p (fun s => A s ∧ B s) = sigProb p A * sigProb p B := by
  classical
  have hA : ∀ q, A (swapOutside D q).1 ↔ A q.1 := fun q =>
    ha _ _ fun f hf => by simp [swapOutside, hf]
  have hB : ∀ q, B (swapOutside D q).1 ↔ B q.2 := fun q =>
    hb _ _ fun f hf => by simp [swapOutside, show f ∉ D from hf]
  simp only [sigProb, sum_filter]
  rw [← mul_one (∑ s, _), ← sum_sigWeight p, sum_mul_sum, sum_mul_sum,
    ← sum_product', ← sum_product', univ_product_univ,
    ← Equiv.sum_comp (swapOutside_involutive D).toPerm]
  refine sum_congr rfl fun q _ => ?_
  change (if A (swapOutside D q).1 ∧ B (swapOutside D q).1 then _
    else _) * sigWeight p (swapOutside D q).2 = _
  have hw := sigWeight_swapOutside p D q
  by_cases h1 : A q.1 <;> by_cases h2 : B q.2 <;>
    simp [hA, hB, h1, h2]; exact hw

end Surgery

theorem factorEvent (h : G.Interface W) (i : G.Forcing) (z : State F N) :
    sigProb G.p (fun s => Set.EqOn (G.evalUnder i s) z (G.visible W)) =
    sigProb G.p (G.localEvent W (G.induced W i.val z) z) *
    sigProb G.p (G.outside W i.val z) := by
  simp_rw [G.splitEvent W h i z]
  apply Surgery.independent _ {f | Sum.inl f ∈ W}
  · intro s t he
    unfold localEvent
    refine exists_congr fun x => and_congr_right fun _ => and_congr_left fun _ => ?_
    exact forall_congr' fun f => forall_congr' fun hf => by rw [he hf]
  · intro s t he
    unfold outside
    refine and_congr_left fun _ => ?_
    exact forall_congr' fun f => forall_congr' fun hf => by rw [he hf]

omit [DecidableEq F] in
theorem transferInterface (r : G.Surgery H W) (h : G.Interface W) : H.Interface W := by
  constructor
  · intro K S b he hc
    exact h.noBlock K S b ((r.blocks K S b hc.2).mpr he) hc
  · intro S b he hc a ha
    unfold visible
    rw [← r.obs]
    exact h.sources S b ((r.edges S b hc.2).mpr he) hc a ha
  · intro S b he hc hb
    rw [← r.control]
    exact h.targets S b ((r.edges S b hc.2).mpr he) hc hb

theorem sameEvent (r : G.Surgery H W) (h : G.Interface W) (eq : G.PartEquiv H W)
    (i : G.Forcing) (j : H.Forcing) (e : i.val = j.val) (z : State F N) :
    sigProb G.p (fun s => Set.EqOn (G.evalUnder i s) z (G.visible W)) =
    sigProb H.p (fun s => Set.EqOn (H.evalUnder j s) z (H.visible W)) := by
  have hp : G.induced W i.val z = H.induced W j.val z := by
    have aux : G.push W z = H.push W z := by
      funext b
      apply propext
      exact exists_congr fun S => and_congr_right fun hn =>
        and_congr (r.edges S b hn) Iff.rfl
    unfold induced
    rw [e, aux]
  have valid : ∀ b v, G.induced W i.val z b = some v → Sum.inr b ∈ W ∧ b ∈ G.ctrl := by
    intro b v hv
    by_cases hb : Sum.inr b ∈ W
    · refine ⟨hb, ?_⟩
      cases m : i.val b with
      | some a => exact i.controllable b a m
      | none =>
        by_cases p : G.push W z b
        · obtain ⟨S, hn, he, _⟩ := p
          exact h.targets S b he ⟨⟨_, .inl rfl, hb⟩, hn⟩ hb
        · simp [induced, hb, m, p, Option.or] at hv
    · simp [induced, hb] at hv
  have ho : G.outside W i.val z = H.outside W j.val z := by
    rw [e]
    funext s
    apply propext
    refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb => ?_
    have a : (∃ S, G.active z S b) ↔ (∃ S, H.active z S b) := by
      refine exists_congr fun S => and_congr (r.edges S b (fun sub => hb (sub (.inl rfl))))
        (and_congr_right fun _ => forall_congr' fun K => ?_)
      rw [r.blocks K S b (fun sub => hb (sub (.inl (.inl rfl))))]
    rw [a]
  rw [G.factorEvent W h, H.factorEvent W (G.transferInterface H W r h),
    eq _ valid z, hp, ho, r.prob]

private theorem marginal {A : Type*} [Fintype A] (p : F → unitInterval)
    (g : Signature F → A) (P : A → Prop) :
    sigProb p (fun s => P (g s)) =
      ∑ a, if P a then sigProb p (fun s => g s = a) else 0 := by
  have aux : ∀ a, (if P a then sigProb p (fun s => g s = a) else 0) =
      ∑ s, if P a then (if g s = a then sigWeight p s else 0) else 0 := by
    intro a
    by_cases h : P a <;> simp [h, sigProb, sum_filter]
  simp_rw [aux]
  simp only [sigProb, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (g s)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- lem:c2-cosmetic -/
theorem cosmeticSurgery (r : G.Surgery H W) (h : G.Interface W) (eq : G.PartEquiv H W) :
    G.Cosmetic H W r := by
  classical
  constructor
  · intro n
    change n.val ∈ G.ctrl ↔ n.val ∈ H.ctrl
    rw [r.control]
  intro i j hi o
  have e : i.val = j.val := by
    funext n
    by_cases hn : n ∈ G.obsv
    · exact hi ⟨n, hn⟩
    · cases a : i.val n with
      | some v => exact (hn (G.ctrl_obsv (i.controllable n v a))).elim
      | none =>
        cases b : j.val n with
        | none => rfl
        | some v => exact (hn (r.obs.symm ▸ H.ctrl_obsv (j.controllable n v b))).elim
  let V := G.visible W
  have ev : V = H.visible W := by simp [V, visible, r.obs]
  let view := fun (x : State F N) (a : V) => x a
  let P := fun (v : V → Bool) => ∀ n : H.obsv,
    v ⟨.inr n.val, ev.symm ▸ (show Sum.inr n.val ∈ H.visible W from .inr ⟨_, n.property, rfl⟩)⟩ = o n
  let : Fintype V := Fintype.ofFinite V
  have left : G.obsProbUnder i (o ∘ Equiv.subtypeEquivRight (fun n => Set.ext_iff.mp r.obs n)) =
      sigProb G.p (fun s => P (view (G.evalUnder i s))) := by
    unfold obsProbUnder sigProb
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro a n
      exact congrFun a ⟨n.val, r.obs.symm ▸ n.property⟩
    · intro a
      funext n
      exact a ⟨n.val, r.obs ▸ n.property⟩
  have right : H.obsProbUnder j o = sigProb H.p (fun s => P (view (H.evalUnder j s))) := by
    unfold obsProbUnder sigProb
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, mem_univ, true_and]
    exact funext_iff
  rw [left, right, marginal, marginal]
  refine sum_congr rfl fun v _ => ?_
  let z : State F N := fun a => if m : a ∈ V then v ⟨a,m⟩ else false
  have aux : ∀ x, view x = v ↔ Set.EqOn x z V := by
    intro x
    constructor
    · intro hx a ha
      simpa [z, ha] using (show x a = v ⟨a,ha⟩ from congrFun hx ⟨a,ha⟩)
    · intro hx
      funext a
      exact (hx a.property).trans (by simp [z, a.property])
  have same := G.sameEvent H W r h eq i j e z
  rw [← ev] at same
  simp_rw [aux]
  rw [same]

end
end CausalGraphs.BCG
