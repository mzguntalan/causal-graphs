import CausalGraphs.Chapter1.ControlTools

/-!
# Minimal control equivalence

TeX (`files/chapters/`): `alg:simplification`, `def:minimally-control-equivalent`, `thm:size-min`,
`prop:simplification-unobservable`.

The BCGs with observable nodes `O` and controllable nodes `C` are represented with the fundamental
nodes `Fin nF` and the unobservable non-fundamental nodes `Fin nU`. Every such BCG has this form
up to renaming its unobservable nodes.
-/

namespace CausalGraphs

/-- A BCG with observable nodes `O` and controllable nodes `C`, up to renaming the others. -/
structure ObsBCG (O : Type*) [Fintype O] (C : Set O) where
  /-- the number of fundamental nodes -/
  nF : ℕ
  /-- the number of unobservable non-fundamental nodes -/
  nU : ℕ
  /-- the BCG -/
  G : BCG (Fin nF) (O ⊕ Fin nU)
  obsv_eq : G.obsv = Set.range Sum.inl
  ctrl_eq : G.ctrl = Sum.inl '' C

/-! ## Control equivalence is an equivalence relation -/

section trans

variable {F N F' N' F'' N'' : Type*} [Fintype F] [Fintype N] [Fintype F'] [Fintype N']
  [Fintype F''] [Fintype N''] [DecidableEq F] [DecidableEq F'] [DecidableEq F'']

open Classical in
/-- The forcing of `G'` that corresponds to a forcing of `G`. -/
noncomputable def BCG.Forcing.transport {G : BCG F N} {G' : BCG F' N'} (e : G.obsv ≃ G'.obsv)
    (hc : ∀ n : G.obsv, (n : N) ∈ G.ctrl ↔ (e n : N') ∈ G'.ctrl) (ι : G.Forcing) :
    G'.Forcing where
  val n := if h : n ∈ G'.obsv then ι.val (e.symm ⟨n, h⟩) else none
  controllable n v hn := by
    split_ifs at hn with h
    simpa using (hc (e.symm ⟨n, h⟩)).1 (ι.controllable _ v hn)

theorem BCG.Forcing.transport_val {G : BCG F N} {G' : BCG F' N'} (e : G.obsv ≃ G'.obsv)
    (hc : ∀ n : G.obsv, (n : N) ∈ G.ctrl ↔ (e n : N') ∈ G'.ctrl) (ι : G.Forcing) (n : G.obsv) :
    (ι.transport e hc).val (e n) = ι.val n := by
  simp [BCG.Forcing.transport]

theorem BCG.CtrlEquiv.trans {G : BCG F N} {G' : BCG F' N'} {G'' : BCG F'' N''}
    {e : G.obsv ≃ G'.obsv} {e' : G'.obsv ≃ G''.obsv} (h : G.CtrlEquiv G' e)
    (h' : G'.CtrlEquiv G'' e') : G.CtrlEquiv G'' (e.trans e') := by
  refine ⟨fun n => (h.1 n).trans (h'.1 (e n)), fun ι ι'' hι o => ?_⟩
  have h1 := h.2 ι (ι.transport e h.1) (fun n => (ι.transport_val e h.1 n).symm) (o ∘ e')
  have h2 := h'.2 (ι.transport e h.1) ι'' (fun m => by
    obtain ⟨n, rfl⟩ := e.surjective m
    rw [ι.transport_val e h.1 n]
    exact hι n) o
  exact h1.trans h2

theorem BCG.CtrlEquiv.refl (G : BCG F N) : G.CtrlEquiv G (Equiv.refl _) := by
  refine ctrlEquiv_of_eval rfl (fun _ => Iff.rfl) fun ι ι' hι s n => ?_
  have : ι = ι' := by
    obtain ⟨v, hv⟩ := ι
    obtain ⟨v', hv'⟩ := ι'
    congr
    funext m
    by_cases hm : m ∈ G.obsv
    · exact hι ⟨m, hm⟩
    · have no : ∀ w : N → Option Bool, (∀ n b, w n = some b → n ∈ G.ctrl) → w m = none :=
        fun w hw => Option.eq_none_iff_forall_ne_some.2 fun b hb => hm (G.ctrl_obsv (hw m b hb))
      rw [no v hv, no v' hv']
  rw [this]
  rfl

end trans

/-! ## Simplification -/

namespace ObsBCG

variable {O : Type*} [Fintype O] {C : Set O}

/-- The common observable nodes of two BCGs. -/
noncomputable def same (H H' : ObsBCG O C) : H.G.obsv ≃ H'.G.obsv :=
  nameEquiv Sum.inl Sum.inl Sum.inl_injective Sum.inl_injective H.obsv_eq H'.obsv_eq

theorem same_apply (H H' : ObsBCG O C) (n : O) (h : .inl n ∈ H.G.obsv) :
    (same H H' ⟨.inl n, h⟩ : O ⊕ Fin H'.nU) = .inl n :=
  nameEquiv_apply _ _ _ _ n h

theorem exists_name (H : ObsBCG O C) (n : H.G.obsv) : ∃ m h, n = ⟨.inl m, h⟩ := by
  obtain ⟨n, hn⟩ := n
  obtain ⟨m, rfl⟩ : n ∈ Set.range Sum.inl := H.obsv_eq ▸ hn
  exact ⟨m, hn, rfl⟩

theorem mem_obsv (H : ObsBCG O C) (n : O) : .inl n ∈ H.G.obsv := H.obsv_eq ▸ ⟨n, rfl⟩

/-- Control equivalence of BCGs with the same observable and controllable nodes. -/
def CtrlEquiv (H H' : ObsBCG O C) : Prop := H.G.CtrlEquiv H'.G (same H H')

theorem CtrlEquiv.refl (H : ObsBCG O C) : H.CtrlEquiv H := by
  have : same H H = Equiv.refl _ := by
    ext n
    obtain ⟨m, h, rfl⟩ := H.exists_name n
    simp [same_apply]
  rw [CtrlEquiv, this]
  exact BCG.CtrlEquiv.refl _

theorem CtrlEquiv.trans {H H' H'' : ObsBCG O C} (h : H.CtrlEquiv H') (h' : H'.CtrlEquiv H'') :
    H.CtrlEquiv H'' := by
  have : same H H'' = (same H H').trans (same H' H'') := by
    ext n
    obtain ⟨m, hm, rfl⟩ := H.exists_name n
    have e : same H H' ⟨.inl m, hm⟩ = ⟨.inl m, H'.mem_obsv m⟩ := Subtype.ext (same_apply _ _ _ _)
    rw [Equiv.trans_apply, e, same_apply, same_apply]
  rw [CtrlEquiv, this]
  exact BCG.CtrlEquiv.trans h h'

/-- `|𝓥|` -/
def numNodes (H : ObsBCG O C) : ℕ := H.nF + (Fintype.card O + H.nU)

/-- The set of causal edges `(S, b)`. -/
def causalEdges (H : ObsBCG O C) :
    Set (Finset (Node (Fin H.nF) (O ⊕ Fin H.nU)) × (O ⊕ Fin H.nU)) := {e | H.G.edge e.1 e.2}

/-- The set of blocking edges `(K, (S, b))`. -/
def blockingEdges (H : ObsBCG O C) : Set (Finset (Node (Fin H.nF) (O ⊕ Fin H.nU)) ×
    (Finset (Node (Fin H.nF) (O ⊕ Fin H.nU)) × (O ⊕ Fin H.nU))) := {e | H.G.block e.1 e.2.1 e.2.2}

noncomputable def numCausal (H : ObsBCG O C) : ℕ := H.causalEdges.ncard

noncomputable def numJointCausal (H : ObsBCG O C) : ℕ := {e ∈ H.causalEdges | 2 ≤ e.1.card}.ncard

noncomputable def numBlocking (H : ObsBCG O C) : ℕ := H.blockingEdges.ncard

noncomputable def numJointBlocking (H : ObsBCG O C) : ℕ :=
  {e ∈ H.blockingEdges | 2 ≤ e.1.card}.ncard

/-- The members of `M` with the smallest value of `f`. -/
def fewest {α : Type*} (f : α → ℕ) (M : Set α) : Set α := {H ∈ M | ∀ H' ∈ M, f H ≤ f H'}

theorem fewest_subset {α : Type*} (f : α → ℕ) (M : Set α) : fewest f M ⊆ M := fun _ h => h.1

theorem fewest_nonempty {α : Type*} (f : α → ℕ) {M : Set α} (h : M.Nonempty) :
    (fewest f M).Nonempty := by
  obtain ⟨H, hH, hmin⟩ := WellFounded.has_min (InvImage.wf f Nat.lt_wfRel.wf) M h
  exact ⟨H, hH, fun H' hH' => not_lt.1 (hmin H' hH')⟩

theorem fewest_eq {α : Type*} {f : α → ℕ} {M : Set α} {H H' : α} (h : H ∈ fewest f M)
    (h' : H' ∈ fewest f M) : f H = f H' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-- Step 1 of `alg:simplification`: the BCGs that are control equivalent to `G`. -/
def M₀ (G : ObsBCG O C) : Set (ObsBCG O C) := {H | H.CtrlEquiv G}

/-- Step 2: the fewest nodes. -/
def M₁ (G : ObsBCG O C) : Set (ObsBCG O C) := fewest numNodes (M₀ G)

/-- Step 3: the fewest joint blocking edges. -/
noncomputable def M₂ (G : ObsBCG O C) : Set (ObsBCG O C) := fewest numJointBlocking (M₁ G)

/-- Step 4: the fewest blocking edges. -/
noncomputable def M₃ (G : ObsBCG O C) : Set (ObsBCG O C) := fewest numBlocking (M₂ G)

/-- Step 5: the fewest joint causal edges. -/
noncomputable def M₄ (G : ObsBCG O C) : Set (ObsBCG O C) := fewest numJointCausal (M₃ G)

/-- TeX `alg:simplification`: `MIN(G)`, the BCGs in `M₄` with the fewest causal edges. -/
noncomputable def MIN (G : ObsBCG O C) : Set (ObsBCG O C) := fewest numCausal (M₄ G)

/-- TeX `def:minimally-control-equivalent`. -/
def MinimallyCtrlEquiv (H G : ObsBCG O C) : Prop := H ∈ MIN G

theorem MIN_subset_M₃ (G : ObsBCG O C) : MIN G ⊆ M₃ G :=
  (fewest_subset _ _).trans (fewest_subset _ _)

theorem MIN_subset_M₁ (G : ObsBCG O C) : MIN G ⊆ M₁ G :=
  (MIN_subset_M₃ G).trans ((fewest_subset _ _).trans (fewest_subset _ _))

/-- TeX `thm:size-min`: `MIN(G)` is non-empty. -/
theorem MIN_nonempty (G : ObsBCG O C) : (MIN G).Nonempty :=
  fewest_nonempty _ <| fewest_nonempty _ <| fewest_nonempty _ <| fewest_nonempty _ <|
    fewest_nonempty _ ⟨G, CtrlEquiv.refl G⟩

/-- TeX `thm:size-min`: the members of `MIN(G)` have the same numbers of nodes, causal edges and
blocking edges, and at most as many nodes as `G`. -/
theorem MIN_same_size (G : ObsBCG O C) : ∃ v ε β, v ≤ G.numNodes ∧
    ∀ H ∈ MIN G, H.numNodes = v ∧ H.numCausal = ε ∧ H.numBlocking = β := by
  obtain ⟨H₀, h₀⟩ := MIN_nonempty G
  exact ⟨_, _, _, (MIN_subset_M₁ G h₀).2 G (CtrlEquiv.refl G), fun H h =>
    ⟨fewest_eq (MIN_subset_M₁ G h) (MIN_subset_M₁ G h₀), fewest_eq h h₀,
      fewest_eq (MIN_subset_M₃ G h) (MIN_subset_M₃ G h₀)⟩⟩

/-! ### The number of wirings -/

/-- A wiring with observable nodes `O`, up to renaming the unobservable nodes. -/
abbrev Wiring (O : Type*) := Σ n : ℕ × ℕ, WiringData (Fin n.1) (O ⊕ Fin n.2)

/-- The wiring of `H`. -/
def wiring (H : ObsBCG O C) : Wiring O := ⟨(H.nF, H.nU), H.G.wiring⟩

open Classical in
/-- The wirings with `k` unobservable nodes, `ε` causal edges and `β` blocking edges. -/
noncomputable def wirings (C : Set O) (k ε β : ℕ) : Finset (Wiring O) :=
  (Finset.range (k + 1)).biUnion fun a =>
    ((Finset.powersetCard ε (Finset.univ :
        Finset (Finset (Node (Fin a) (O ⊕ Fin (k - a))) × (O ⊕ Fin (k - a))))).sigma fun E =>
      Finset.powersetCard β ((Finset.univ : Finset (Finset (Node (Fin a) (O ⊕ Fin (k - a))))) ×ˢ
        E)).image fun q => ⟨(a, k - a), fun S b => (S, b) ∈ q.1, fun K S b => (K, (S, b)) ∈ q.2,
          Set.range Sum.inl, Sum.inl '' C⟩

theorem card_wirings_le (C : Set O) (k ε β v : ℕ) (hv : v = Fintype.card O + k) :
    (wirings C k ε β).card ≤
      (k + 1) * (Nat.choose (v * 2 ^ v) ε * Nat.choose (ε * 2 ^ v) β) := by
  classical
  rw [← Finset.card_range (k + 1)]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun a ha => ?_
  have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hnode : Fintype.card (Node (Fin a) (O ⊕ Fin (k - a))) = v := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_sigma]
  have hE : ∀ E ∈ Finset.powersetCard ε (Finset.univ :
      Finset (Finset (Node (Fin a) (O ⊕ Fin (k - a))) × (O ⊕ Fin (k - a)))),
      (Finset.powersetCard β ((Finset.univ :
        Finset (Finset (Node (Fin a) (O ⊕ Fin (k - a))))) ×ˢ E)).card =
        Nat.choose (ε * 2 ^ v) β := by
    intro E hE
    rw [Finset.card_powersetCard, Finset.card_product, Finset.card_univ, Fintype.card_finset,
      hnode, (Finset.mem_powersetCard.1 hE).2, mul_comm]
  rw [Finset.sum_congr rfl hE, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
  refine Nat.mul_le_mul_right _ (Nat.choose_le_choose _ ?_)
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, hnode, mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

theorem wiring_mem_wirings (H : ObsBCG O C) :
    H.wiring ∈ wirings C (H.nF + H.nU) H.numCausal H.numBlocking := by
  classical
  obtain ⟨nF, nU, G, ho, hc⟩ := H
  simp only [wirings, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_sigma,
    Finset.mem_powersetCard]
  refine ⟨nF, by omega, ?_⟩
  have hk : nF + nU - nF = nU := by omega
  rw [hk]
  let H : ObsBCG O C := ⟨nF, nU, G, ho, hc⟩
  refine ⟨⟨H.causalEdges.toFinset, H.blockingEdges.toFinset⟩, ⟨⟨Finset.subset_univ _, ?_⟩,
    ?_, ?_⟩, ?_⟩
  · exact (Set.ncard_eq_toFinset_card' _).symm
  · rintro ⟨K, S, b⟩ h
    have h' : G.block K S b := Set.mem_toFinset.1 h
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, Set.mem_toFinset.2 (G.block_edge K S b h')⟩
  · exact (Set.ncard_eq_toFinset_card' _).symm
  · have hE : (fun S b => (S, b) ∈ H.causalEdges.toFinset) = G.edge := by
      funext S b; exact propext Set.mem_toFinset
    have hB : (fun K S b => (K, (S, b)) ∈ H.blockingEdges.toFinset) = G.block := by
      funext K S b; exact propext Set.mem_toFinset
    simp only [wiring, BCG.wiring, ho, hc]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext hE (Prod.ext hB rfl)))

/-- TeX `thm:size-min`: the bound on the number of wirings in `MIN(G)`. -/
theorem card_wirings_MIN_le (G : ObsBCG O C) {v ε β : ℕ}
    (h : ∀ H ∈ MIN G, H.numNodes = v ∧ H.numCausal = ε ∧ H.numBlocking = β) :
    (wiring '' MIN G).Finite ∧ (wiring '' MIN G).ncard ≤
      (v - Fintype.card O + 1) * Nat.choose (v * 2 ^ v) ε * Nat.choose (ε * 2 ^ v) β := by
  obtain ⟨H₀, h₀⟩ := MIN_nonempty G
  have hv : v = Fintype.card O + (v - Fintype.card O) := by
    have := (h H₀ h₀).1
    unfold numNodes at this
    omega
  have hsub : wiring '' MIN G ⊆ ↑(wirings C (v - Fintype.card O) ε β) := by
    rintro _ ⟨H, hH, rfl⟩
    obtain ⟨h1, rfl, rfl⟩ := h H hH
    have : v - Fintype.card O = H.nF + H.nU := by unfold numNodes at h1; omega
    rw [this]
    exact H.wiring_mem_wirings
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [mul_assoc]
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact card_wirings_le C _ ε β v hv

end ObsBCG

/-! ## A BCG with given rules -/

section rules

variable {F N : Type*} [Fintype F] [Fintype N]

open Classical in
/-- The BCG in which each node `n` follows the rule `g n`. The rule may use the nodes of smaller
rank, is OFF if they are all OFF, and is not always OFF. -/
noncomputable def BCG.ofRules (g : N → State F N → Bool) (r : Node F N → ℕ)
    (h0 : ∀ n, g n (fun _ => false) = false) (h1 : ∀ n, ∃ z, g n z = true)
    (hr : ∀ n z z', (∀ u, r u < r (.inr n) → z u = z' u) → g n z = g n z')
    (obsv ctrl : Set N) (hc : ctrl ⊆ obsv) (p : F → unitInterval) : BCG F N where
  edge S n := ∃ z, g n z = true ∧ S = Finset.univ.filter fun u => r u < r (.inr n) ∧ z u = true
  block K S n := (∃ z, g n z = true ∧
    S = Finset.univ.filter fun u => r u < r (.inr n) ∧ z u = true) ∧
      ∃ u, r u < r (.inr n) ∧ u ∉ S ∧ K = {u}
  edge_nonempty := by
    rintro _ n ⟨z, hz, rfl⟩
    by_contra hne
    have := hr n z (fun _ => false) fun u hu => by
      by_contra hzu
      exact hne ⟨u, by simpa [hu] using hzu⟩
    rw [hz, h0] at this
    cases this
  block_nonempty := by rintro _ S n ⟨-, u, -, -, rfl⟩; exact Finset.singleton_nonempty u
  block_edge _ _ _ h := h.1
  obsv := obsv
  ctrl := ctrl
  ctrl_obsv := hc
  p := p
  has_parent n := by obtain ⟨z, hz⟩ := h1 n; exact ⟨_, z, hz, rfl⟩
  acyclic := acyclic_of_rank r (by
    rintro u (_ | n) h
    · exact h.elim
    · rcases h with ⟨_, ⟨z, -, rfl⟩, hu⟩ | ⟨_, S, ⟨-, w, hw, -, rfl⟩, hu⟩
      · exact (Finset.mem_filter.1 hu).2.1
      · rw [Finset.mem_singleton.1 hu]; exact hw)
  block_disjoint := by
    rintro _ S n ⟨-, u, -, hu, rfl⟩
    exact Finset.disjoint_singleton_left.2 hu

theorem BCG.active_ofRules_iff {g : N → State F N → Bool} {r h0 h1}
    {hr : ∀ n z z', (∀ u, r u < r (.inr n) → z u = z' u) → g n z = g n z'} {obsv ctrl hc p}
    (x : State F N) (n : N) :
    (∃ S, (BCG.ofRules g r h0 h1 hr obsv ctrl hc p).active x S n) ↔ g n x = true := by
  classical
  constructor
  · rintro ⟨S, ⟨z, hz, hS⟩, hon, hoff⟩
    rw [← hz]
    refine hr n x z fun u hu => ?_
    by_cases huS : u ∈ S
    · rw [hon u huS]
      rw [hS] at huS
      exact (Finset.mem_filter.1 huS).2.2.symm
    · obtain ⟨c, hc, hxc⟩ := hoff {u} ⟨⟨z, hz, hS⟩, u, hu, huS, rfl⟩
      rw [Finset.mem_singleton.1 hc] at hxc
      rw [hxc]
      rw [hS] at huS
      simpa [hu] using huS
  · intro hx
    refine ⟨_, ⟨x, hx, rfl⟩, fun a ha => (Finset.mem_filter.1 ha).2.2, ?_⟩
    rintro _ ⟨-, u, hu, huS, rfl⟩
    exact ⟨u, Finset.mem_singleton_self u, by simpa [hu] using huS⟩

end rules

/-! ## Unobservable intermediate nodes -/

namespace ObsBCG

variable {O : Type*} [Fintype O] {C : Set O}

/-- The nodes that remain when the unobservable non-fundamental nodes are removed. -/
def incl (H : ObsBCG O C) : Node (Fin H.nF) (O ⊕ Fin 0) → Node (Fin H.nF) (O ⊕ Fin H.nU)
  | .inl f => .inl f
  | .inr (.inl n) => .inr (.inl n)
  | .inr (.inr i) => i.elim0

/-- `H` with all observable nodes controllable. -/
def allCtrl (H : ObsBCG O C) : BCG (Fin H.nF) (O ⊕ Fin H.nU) := H.G.withCtrl H.G.obsv subset_rfl

/-- Force every observable node to its state in `z`. -/
def pin (H : ObsBCG O C) (z : State (Fin H.nF) (O ⊕ Fin 0)) : H.allCtrl.Forcing where
  val := Sum.elim (fun n => some (z (.inr (.inl n)))) fun _ => none
  controllable := by
    rintro (n | i) v h
    · exact H.mem_obsv n
    · cases h

/-- The state of `H` in which the fundamental and observable nodes have their states in `z`, and
the other nodes follow their rules. -/
noncomputable def fill (H : ObsBCG O C) (z : State (Fin H.nF) (O ⊕ Fin 0)) :
    State (Fin H.nF) (O ⊕ Fin H.nU) := H.allCtrl.evalUnder (H.pin z) fun f => z (.inl f)

theorem fill_obs (H : ObsBCG O C) (z) (n : O) : H.fill z (.inr (.inl n)) = z (.inr (.inl n)) :=
  (H.allCtrl.evalUnder_consistent (H.pin z) _).1 (.inl n)

theorem fill_unobs (H : ObsBCG O C) (z) (i : Fin H.nU) :
    H.fill z (.inr (.inr i)) = true ↔ ∃ S, H.G.active (H.fill z) S (.inr i) :=
  (H.allCtrl.evalUnder_consistent (H.pin z) _).1 (.inr i)

theorem fill_fund (H : ObsBCG O C) (z) (f) : H.fill z (.inl f) = z (.inl f) :=
  H.allCtrl.evalUnder_inl _ _ f

theorem fill_unique (H : ObsBCG O C) (z) {x : State (Fin H.nF) (O ⊕ Fin H.nU)}
    (hf : ∀ f, x (.inl f) = z (.inl f)) (ho : ∀ n, x (.inr (.inl n)) = z (.inr (.inl n)))
    (hu : ∀ i, x (.inr (.inr i)) = true ↔ ∃ S, H.G.active x S (.inr i)) : x = H.fill z := by
  refine H.allCtrl.consistentUnder_unique (ι := H.pin z) ?_
    (H.allCtrl.evalUnder_consistent (H.pin z) _).1 fun f => (hf f).trans (H.fill_fund z f).symm
  rintro (n | i)
  · exact ho n
  · exact hu i

open Classical in
/-- The rule of an observable node after substitution. -/
noncomputable def subst (H : ObsBCG O C) (n : O ⊕ Fin 0) (z : State (Fin H.nF) (O ⊕ Fin 0)) :
    Bool :=
  match n with
  | .inl n => decide (∃ S, H.G.active (H.fill z) S (.inl n))
  | .inr i => i.elim0

theorem subst_allOff (H : ObsBCG O C) (n) : H.subst n (fun _ => false) = false := by
  obtain n | i := n
  · have h : (fun _ => false) = H.fill fun _ => false :=
      H.fill_unique _ (fun _ => rfl) (fun _ => rfl) fun i => by
        refine iff_of_false (by simp) ?_
        rintro ⟨S, he, hS, -⟩
        obtain ⟨a, ha⟩ := H.G.edge_nonempty _ _ he
        exact absurd (hS a ha) (by simp)
    simp only [subst, ← h, decide_eq_false_iff_not]
    rintro ⟨S, he, hS, -⟩
    obtain ⟨a, ha⟩ := H.G.edge_nonempty _ _ he
    exact absurd (hS a ha) (by simp)
  · exact i.elim0

theorem fill_congr (H : ObsBCG O C) {r : Node (Fin H.nF) (O ⊕ Fin H.nU) → ℕ}
    (hr : ∀ u v, dep H.G.edge H.G.block u v → r u < r v) {z z'} {k : ℕ}
    (h : ∀ u, r (H.incl u) < k → z u = z' u) (v) (hv : r v < k) : H.fill z v = H.fill z' v := by
  induction v using H.G.dep_wf.induction with
  | _ v IH =>
    match v with
    | .inl f => rw [fill_fund, fill_fund]; exact h (.inl f) hv
    | .inr (.inl n) => rw [fill_obs, fill_obs]; exact h (.inr (.inl n)) hv
    | .inr (.inr i) =>
      rw [Bool.eq_iff_iff, fill_unobs, fill_unobs]
      exact exists_congr fun S =>
        H.G.active_congr (fun u hu => IH u hu ((hr _ _ hu).trans hv)) S

/-- If every observable node can be ON without being forced, there is a control equivalent BCG with
the same fundamental nodes and no unobservable non-fundamental node. -/
theorem exists_without_unobservable (H : ObsBCG O C)
    (hon : ∀ n : O, ∃ (ι : H.G.Forcing) (s : Signature (Fin H.nF)),
      ι.val (.inl n) = none ∧ H.G.evalUnder ι s (.inr (.inl n)) = true) :
    ∃ K : ObsBCG O C, K.CtrlEquiv H ∧ K.nF = H.nF ∧ K.nU = 0 := by
  classical
  have hunf : ∀ (ι : H.G.Forcing) (i : Fin H.nU), ι.val (.inr i) = none := fun ι i =>
    Option.eq_none_iff_forall_ne_some.2 fun v hv => by
      have := ι.controllable _ v hv
      rw [H.ctrl_eq] at this
      obtain ⟨_, _, h⟩ := this
      cases h
  have hfill : ∀ (ι : H.G.Forcing) s,
      H.G.evalUnder ι s = H.fill fun u => H.G.evalUnder ι s (H.incl u) := fun ι s =>
    H.fill_unique _ (fun _ => rfl) (fun _ => rfl) fun i => by
      have := (H.G.evalUnder_consistent ι s).1 (.inr i)
      rwa [hunf] at this
  have hrule : ∀ (ι : H.G.Forcing) s (n : O), ι.val (.inl n) = none →
      (H.G.evalUnder ι s (.inr (.inl n)) = true ↔
        H.subst (.inl n) (fun u => H.G.evalUnder ι s (H.incl u)) = true) := fun ι s n hn => by
    have := (H.G.evalUnder_consistent ι s).1 (.inl n)
    rw [hn] at this
    simp only [subst, decide_eq_true_eq, ← hfill]
    exact this
  obtain ⟨r, hr⟩ := H.G.exists_rank
  let K : BCG (Fin H.nF) (O ⊕ Fin 0) := .ofRules H.subst (r ∘ H.incl) H.subst_allOff
    (by
      rintro (n | i)
      · obtain ⟨ι, s, hn, h⟩ := hon n
        exact ⟨_, (hrule ι s n hn).1 h⟩
      · exact i.elim0)
    (by
      rintro (n | i) z z' h
      · simp only [subst]
        refine decide_eq_decide.2 (exists_congr fun S => H.G.active_congr (fun u hu => ?_) S)
        exact H.fill_congr hr h u (hr _ _ hu)
      · exact i.elim0)
    (Set.range Sum.inl) (Sum.inl '' C) (Set.image_subset_range _ _) H.G.p
  let K' : ObsBCG O C := ⟨H.nF, 0, K, rfl, rfl⟩
  refine ⟨K', ?_, rfl, rfl⟩
  refine ctrlEquiv_of_eval (G := K) (G' := H.G) rfl ?_ ?_
  · intro n
    obtain ⟨m, hm, rfl⟩ := K'.exists_name n
    rw [same_apply, H.ctrl_eq]
    change Sum.inl m ∈ Sum.inl '' C ↔ _
    simp
  · intro ι ι' hι s n
    obtain ⟨m, hm, rfl⟩ := K'.exists_name n
    rw [same_apply]
    have hv : ∀ m, ι.val (.inl m) = ι'.val (.inl m) := fun m => by
      have := hι ⟨.inl m, K'.mem_obsv m⟩
      rwa [same_apply] at this
    have hK : K.evalUnder ι s = fun u => H.G.evalUnder ι' s (H.incl u) := by
      refine K.consistentUnder_unique (K.evalUnder_consistent ι s).1 ?_ fun f => ?_
      · rintro (n | i)
        · cases h : ι.val (.inl n) with
          | some v =>
            have := (H.G.evalUnder_consistent ι' s).1 (.inl n)
            rw [← hv, h] at this
            exact this
          | none =>
            exact (hrule ι' s n (by rw [← hv, h])).trans (BCG.active_ofRules_iff _ _).symm
        · exact i.elim0
      · exact (K.evalUnder_inl ι s f).trans (H.G.evalUnder_inl ι' s f).symm
    exact congrFun hK (.inr (.inl m))

/-- TeX `prop:simplification-unobservable`. -/
theorem MIN_no_unobservable (G : ObsBCG O C)
    (hon : ∀ n : O, ∃ (ι : G.G.Forcing) (s : Signature (Fin G.nF)), ι.val (.inl n) = none ∧
      0 < sigWeight G.G.p s ∧ G.G.evalUnder ι s (.inr (.inl n)) = true)
    {H : ObsBCG O C} (hH : H ∈ MIN G) : H.nU = 0 := by
  have hM := MIN_subset_M₁ G hH
  have hGH : G.G.CtrlEquiv H.G (same H G).symm := BCG.CtrlEquiv.symm hM.1
  have hs : ∀ n h, (same H G).symm ⟨.inl n, h⟩ = ⟨.inl n, H.mem_obsv n⟩ := fun n h => by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (same_apply H G n _).symm
  obtain ⟨K, hK, hF, hU⟩ := H.exists_without_unobservable fun n => by
    obtain ⟨ι, s, hn, hw, hx⟩ := hon n
    obtain ⟨t, -, ht⟩ := exists_signature_of_obsProbUnder_eq
      (hGH.2 ι (ι.transport _ hGH.1) fun m => (ι.transport_val _ hGH.1 m).symm) hw
    refine ⟨ι.transport _ hGH.1, t, ?_, ?_⟩
    · have := ι.transport_val _ hGH.1 ⟨.inl n, G.mem_obsv n⟩
      rw [hs] at this
      exact this.trans hn
    · have := ht ⟨.inl n, G.mem_obsv n⟩
      rw [hs] at this
      exact this.symm.trans hx
  have := hM.2 K (hK.trans hM.1)
  unfold numNodes at this
  omega

end ObsBCG

end CausalGraphs
