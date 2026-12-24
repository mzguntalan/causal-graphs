import CausalGraphs.Chapter1.ControlTools

/-!
# Observations do not determine the wiring

TeX (`files/chapters/`): `prop:observations-wiring`.

In part (3), `G'` has one non-fundamental node more than `G`. Its non-fundamental nodes are
`Option N`: `some n` is the node `n` of `G`, and `none` is the added node `m`.
-/

namespace CausalGraphs

variable {F N : Type*} [Fintype F] [Fintype N]

/-- TeX `prop:observations-wiring` (1). -/
theorem wiringOn_empty (G : BCG F N) :
    G.wiringOn (Sum.inr '' ∅) = (fun _ _ => False, fun _ _ _ => False, ∅, ∅) := by
  simp [BCG.wiringOn]

/-- TeX `prop:observations-wiring` (2). -/
theorem wiringOn_singleton (G : BCG F N) {q : N} (hq : q ∈ G.obsv) :
    G.wiringOn (Sum.inr '' {q}) = (fun _ _ => False, fun _ _ _ => False, {q}, G.ctrl ∩ {q}) := by
  have key : ∀ S b, G.edge S b → (S : Set (Node F N)) ⊆ {.inr q} → b ≠ q := by
    rintro S b he hS rfl
    obtain ⟨a, ha⟩ := G.edge_nonempty S b he
    have : a = .inr b := hS ha
    exact G.acyclic (.inr b) (.single (Or.inl ⟨S, he, this ▸ ha⟩))
  have h1 : ∀ S b, ¬ (G.edge S b ∧ (S : Set (Node F N)) ⊆ {.inr q} ∧ b = q) :=
    fun S b h => key S b h.1 h.2.1 h.2.2
  have h2 : ∀ K S b, ¬ (G.block K S b ∧ (K : Set (Node F N)) ⊆ {.inr q} ∧
      (S : Set (Node F N)) ⊆ {.inr q} ∧ b = q) :=
    fun K S b h => key S b (G.block_edge K S b h.1) h.2.2.1 h.2.2.2
  have h3 : {n | n ∈ G.obsv ∧ n = q} = {q} := by
    ext n; exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  simp only [BCG.wiringOn, Set.image_singleton, Set.mem_singleton_iff, Sum.inr.injEq, h1, h2, h3]
  rfl

/-- The nodes of `G` as nodes of `G'`. -/
def emb : Node F N ↪ Node F (Option N) where
  toFun := Sum.map id some
  inj' := Function.Injective.sumMap Function.injective_id (Option.some_injective N)

/-- The wiring `W`, with the nodes read as nodes of `G'`. -/
def WiringData.embed (W : WiringData F N) : WiringData F (Option N) :=
  (fun S n => ∃ R b, W.1 R b ∧ S = R.map emb ∧ n = some b,
   fun K S n => ∃ L R b, W.2.1 L R b ∧ K = L.map emb ∧ S = R.map emb ∧ n = some b,
   some '' W.2.2.1, some '' W.2.2.2)

namespace AddNode

/-- The added node. -/
abbrev m : Node F (Option N) := .inr none

theorem m_notMem_map (S : Finset (Node F N)) : (m : Node F (Option N)) ∉ S.map emb := by
  simp only [Finset.mem_map, not_exists, not_and]
  rintro (f | n) - h <;> simp [emb, m] at h

/-- The state of `G'` that extends the state `x` of `G`: `m` has the state of `a`. -/
def ext (a : N) (x : State F N) : State F (Option N)
  | .inl f => x (.inl f)
  | .inr (some n) => x (.inr n)
  | .inr none => x (.inr a)

theorem ext_emb (a : N) (x : State F N) (u) : ext a x (emb u) = x u := by
  rcases u with f | n <;> rfl

theorem ext_map (a : N) (x : State F N) (S : Finset (Node F N)) :
    (∀ u ∈ S.map emb, ext a x u = true) ↔ ∀ u ∈ S, x u = true := by
  constructor
  · intro h u hu
    rw [← ext_emb a x u]
    exact h _ (Finset.mem_map_of_mem _ hu)
  · intro h v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
    rw [ext_emb]
    exact h u hu

open Classical in
/-- A rank for `G'`, from a rank `r` of `G` with `r a ≤ r b`. -/
noncomputable def rank (r : Node F N → ℕ) (a b : N) : Node F (Option N) → ℕ
  | .inl f => 4 * r (.inl f)
  | .inr (some n) => 4 * r (.inr n) + if n = b then 2 else 0
  | .inr none => 4 * r (.inr a) + 1

theorem rank_emb_lt {r : Node F N → ℕ} {a b : N} {u : Node F N} {n : N} (h : r u < r (.inr n)) :
    rank r a b (emb u) < rank r a b (.inr (some n)) := by
  classical
  rcases u with f | k
  · change 4 * r (.inl f) < 4 * r (.inr n) + _; omega
  · change 4 * r (.inr k) + (if k = b then 2 else 0) < 4 * r (.inr n) + _
    split_ifs <;> omega

variable (G : BCG F N) (a b : N)

/-- The set of sources of the edge of `G'` that corresponds to `(S, n)`: the edge `(a, b)` is
replaced by `(m, b)`. -/
def redirect [DecidableEq F] [DecidableEq N] (S : Finset (Node F N)) (n : N) :
    Finset (Node F (Option N)) := if S = {.inr a} ∧ n = b then {m} else S.map emb

variable [DecidableEq F] [DecidableEq N]

theorem redirect_injective {S R : Finset (Node F N)} {n : N}
    (h : redirect a b S n = redirect a b R n) : S = R := by
  unfold redirect at h
  split_ifs at h with h1 h2 h2
  · rw [h1.1, h2.1]
  · exact absurd (h ▸ Finset.mem_singleton_self m) (m_notMem_map R)
  · exact absurd (h.symm ▸ Finset.mem_singleton_self m) (m_notMem_map S)
  · exact Finset.map_injective _ h

theorem redirect_on (x : State F N) (S : Finset (Node F N)) (n : N) :
    (∀ u ∈ redirect a b S n, ext a x u = true) ↔ ∀ u ∈ S, x u = true := by
  unfold redirect
  split_ifs with h
  · simp [h.1, ext]
  · exact ext_map a x S

/-- `(a, b)` is an edge of `G`: redirect it through `m`. -/
noncomputable def through (r : Node F N → ℕ) (hr : ∀ u v, dep G.edge G.block u v → r u < r v)
    (hab : a ≠ b) (hle : r (.inr a) ≤ r (.inr b)) : BCG F (Option N) where
  edge S n := match n with
    | none => S = {.inr (some a)}
    | some n => ∃ R, G.edge R n ∧ S = redirect a b R n
  block K S n := match n with
    | none => False
    | some n => ∃ L R, G.block L R n ∧ K = L.map emb ∧ S = redirect a b R n
  edge_nonempty := by
    rintro S (_ | n) h
    · exact h ▸ Finset.singleton_nonempty _
    · obtain ⟨R, hR, rfl⟩ := h
      unfold redirect
      split_ifs
      · exact Finset.singleton_nonempty _
      · exact (G.edge_nonempty R n hR).map
  block_nonempty := by
    rintro K S (_ | n) h
    · exact h.elim
    · obtain ⟨L, R, h, rfl, -⟩ := h
      exact (G.block_nonempty L R n h).map
  block_edge := by
    rintro K S (_ | n) h
    · exact h.elim
    · obtain ⟨L, R, h, -, rfl⟩ := h
      exact ⟨R, G.block_edge L R n h, rfl⟩
  obsv := some '' G.obsv
  ctrl := some '' G.ctrl
  ctrl_obsv := Set.image_mono G.ctrl_obsv
  p := G.p
  has_parent := by
    rintro (_ | n)
    · exact ⟨_, rfl⟩
    · obtain ⟨S, hS⟩ := G.has_parent n
      exact ⟨_, S, hS, rfl⟩
  acyclic := acyclic_of_rank (rank r a b) (by
    rintro u (_ | _ | n) h
    · exact h.elim
    · rcases h with ⟨_, rfl, hu⟩ | ⟨_, _, h, _⟩
      · rw [Finset.mem_singleton.1 hu]
        simp [rank, hab]
      · exact h.elim
    · rcases h with ⟨_, ⟨R, hR, rfl⟩, hu⟩ | ⟨_, _, ⟨L, R, h, rfl, -⟩, hu⟩
      · unfold redirect at hu
        split_ifs at hu with h
        · rw [Finset.mem_singleton.1 hu, h.2]
          simp only [rank, if_true]
          omega
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
          exact rank_emb_lt (hr _ _ (Or.inl ⟨R, hR, hw⟩))
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
        exact rank_emb_lt (hr _ _ (Or.inr ⟨L, R, h, hw⟩)))
  block_disjoint := by
    rintro K S (_ | n) h
    · exact h.elim
    · obtain ⟨L, R, h, rfl, rfl⟩ := h
      unfold redirect
      split_ifs
      · exact Finset.disjoint_singleton_right.2 (m_notMem_map L)
      · exact (Finset.disjoint_map _).2 (G.block_disjoint L R n h)

/-- `(a, b)` is not an edge of `G`: add it, with a blocking edge from `m`. -/
noncomputable def blocked (r : Node F N → ℕ) (hr : ∀ u v, dep G.edge G.block u v → r u < r v)
    (hab : a ≠ b) (hle : r (.inr a) ≤ r (.inr b)) : BCG F (Option N) where
  edge S n := match n with
    | none => S = {.inr (some a)}
    | some n => (∃ R, G.edge R n ∧ S = R.map emb) ∨ (n = b ∧ S = {.inr (some a)})
  block K S n := match n with
    | none => False
    | some n => (∃ L R, G.block L R n ∧ K = L.map emb ∧ S = R.map emb) ∨
        (n = b ∧ S = {.inr (some a)} ∧ K = {m})
  edge_nonempty := by
    rintro S (_ | n) h
    · exact h ▸ Finset.singleton_nonempty _
    · rcases h with ⟨R, hR, rfl⟩ | ⟨-, rfl⟩
      · exact (G.edge_nonempty R n hR).map
      · exact Finset.singleton_nonempty _
  block_nonempty := by
    rintro K S (_ | n) h
    · exact h.elim
    · rcases h with ⟨L, R, h, rfl, -⟩ | ⟨-, -, rfl⟩
      · exact (G.block_nonempty L R n h).map
      · exact Finset.singleton_nonempty _
  block_edge := by
    rintro K S (_ | n) h
    · exact h.elim
    · rcases h with ⟨L, R, h, -, rfl⟩ | ⟨rfl, rfl, -⟩
      · exact Or.inl ⟨R, G.block_edge L R n h, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  obsv := some '' G.obsv
  ctrl := some '' G.ctrl
  ctrl_obsv := Set.image_mono G.ctrl_obsv
  p := G.p
  has_parent := by
    rintro (_ | n)
    · exact ⟨_, rfl⟩
    · obtain ⟨S, hS⟩ := G.has_parent n
      exact ⟨_, Or.inl ⟨S, hS, rfl⟩⟩
  acyclic := acyclic_of_rank (rank r a b) (by
    have ha : rank r a b (.inr (some a)) < rank r a b (.inr (some b)) := by
      simp only [rank, hab, if_true, if_false]; omega
    rintro u (_ | _ | n) h
    · exact h.elim
    · rcases h with ⟨_, rfl, hu⟩ | ⟨_, _, h, _⟩
      · rw [Finset.mem_singleton.1 hu]
        simp [rank, hab]
      · exact h.elim
    · rcases h with ⟨_, ⟨R, hR, rfl⟩ | ⟨rfl, rfl⟩, hu⟩ |
        ⟨_, _, ⟨L, R, h, rfl, -⟩ | ⟨rfl, -, rfl⟩, hu⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
        exact rank_emb_lt (hr _ _ (Or.inl ⟨R, hR, hw⟩))
      · rw [Finset.mem_singleton.1 hu]; exact ha
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
        exact rank_emb_lt (hr _ _ (Or.inr ⟨L, R, h, hw⟩))
      · rw [Finset.mem_singleton.1 hu]
        simp only [rank, if_true]
        omega)
  block_disjoint := by
    rintro K S (_ | n) h
    · exact h.elim
    · rcases h with ⟨L, R, h, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
      · exact (Finset.disjoint_map _).2 (G.block_disjoint L R n h)
      · simp

variable {G a b} {r : Node F N → ℕ} {hr : ∀ u v, dep G.edge G.block u v → r u < r v}
  {hab : a ≠ b} {hle : r (.inr a) ≤ r (.inr b)}

theorem through_consistent {x : State F N} (hx : G.Consistent x) :
    (through G a b r hr hab hle).Consistent (ext a x) := by
  rintro (_ | n)
  · constructor
    · intro h
      have he : (through G a b r hr hab hle).edge
          (Finset.cons (.inr (some a)) ∅ (Finset.notMem_empty _)) none := by
        change _ = _
        rfl
      exact ⟨_, he, by simpa [ext] using h, fun _ h => h.elim⟩
    · rintro ⟨S, hS, h, -⟩
      have hS : S = {.inr (some a)} := hS
      exact h (.inr (some a)) (by simp [hS])
  · refine (hx n).trans ⟨?_, ?_⟩
    · rintro ⟨S, he, hS, hK⟩
      refine ⟨_, ⟨S, he, rfl⟩, (redirect_on a b x S n).2 hS, ?_⟩
      rintro _ ⟨L, R, h, rfl, e⟩
      obtain rfl := redirect_injective a b e
      obtain ⟨c, hc, hxc⟩ := hK L h
      exact ⟨emb c, Finset.mem_map_of_mem _ hc, by rw [ext_emb, hxc]⟩
    · rintro ⟨_, ⟨S, he, rfl⟩, hS, hK⟩
      refine ⟨S, he, (redirect_on a b x S n).1 hS, fun L h => ?_⟩
      obtain ⟨c, hc, hxc⟩ := hK _ ⟨L, S, h, rfl, rfl⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hc
      exact ⟨d, hd, by rwa [ext_emb] at hxc⟩

theorem blocked_consistent (hE : ¬ G.edge {.inr a} b) {x : State F N} (hx : G.Consistent x) :
    (blocked G a b r hr hab hle).Consistent (ext a x) := by
  have hmap : ({.inr (some a)} : Finset (Node F (Option N))) =
      ({.inr a} : Finset (Node F N)).map emb := by simp [emb]
  rintro (_ | n)
  · constructor
    · intro h
      have he : (blocked G a b r hr hab hle).edge
          (Finset.cons (.inr (some a)) ∅ (Finset.notMem_empty _)) none := by
        change _ = _
        rfl
      exact ⟨_, he, by simpa [ext] using h, fun _ h => h.elim⟩
    · rintro ⟨S, hS, h, -⟩
      have hS : S = {.inr (some a)} := hS
      exact h (.inr (some a)) (by simp [hS])
  · refine (hx n).trans ⟨?_, ?_⟩
    · rintro ⟨S, he, hS, hK⟩
      refine ⟨S.map emb, Or.inl ⟨S, he, rfl⟩, (ext_map a x S).2 hS, ?_⟩
      rintro _ (⟨L, R, h, rfl, e⟩ | ⟨rfl, e, -⟩)
      · obtain rfl := Finset.map_injective _ e
        obtain ⟨c, hc, hxc⟩ := hK L h
        exact ⟨emb c, Finset.mem_map_of_mem _ hc, by rw [ext_emb, hxc]⟩
      · rw [hmap] at e
        exact absurd (Finset.map_injective _ e ▸ he) hE
    · rintro ⟨_, ⟨S, he, rfl⟩ | ⟨rfl, rfl⟩, hS, hK⟩
      · refine ⟨S, he, (ext_map a x S).1 hS, fun L h => ?_⟩
        obtain ⟨c, hc, hxc⟩ := hK _ (Or.inl ⟨L, S, h, rfl, rfl⟩)
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hc
        exact ⟨d, hd, by rwa [ext_emb] at hxc⟩
      · obtain ⟨c, hc, hxc⟩ := hK {m} (Or.inr ⟨rfl, rfl, rfl⟩)
        rw [Finset.mem_singleton.1 hc] at hxc
        have h1 : x (.inr a) = true := hS (.inr (some a)) (by simp)
        have h2 : x (.inr a) = false := hxc
        rw [h1] at h2
        cases h2

/-- The observable nodes of `G` and `G'`. -/
noncomputable def same (G : BCG F N) : G.obsv ≃ (some '' G.obsv : Set (Option N)) :=
  Equiv.Set.image some G.obsv (Option.some_injective N)

/-- If `ext a x` is the state of `G'` for the state `x` of `G`, then `G'` is observationally
equivalent to `G`. -/
theorem obsEquiv_of_ext {G' : BCG F (Option N)} (ho : G'.obsv = some '' G.obsv) (hp : G'.p = G.p)
    (h : ∀ x, G.Consistent x → G'.Consistent (ext a x)) :
    G.ObsEquiv G' ((same G).trans (Equiv.subtypeEquivRight fun n => by rw [ho])) := by
  refine obsEquiv_of_signatures (Equiv.refl _) (fun s => by rw [hp]; rfl) fun s n => ?_
  have : G'.eval s = ext a (G.eval s) :=
    G'.consistent_unique (G'.eval_consistent s).1 (h _ (G.eval_consistent s).1) fun f => by
      rw [G'.eval_inl]; exact (G.eval_inl s f).symm
  rw [G.evalUnder_noForcing, G'.evalUnder_noForcing]
  exact (congrFun this (.inr (some n))).symm

end AddNode

/-- TeX `prop:observations-wiring` (3): `G'` has the same fundamental nodes, probabilities,
observable nodes and controllable nodes as `G`, is observationally equivalent to `G`, and has a
different wiring on `Q`. -/
theorem observations_do_not_determine_wiring [DecidableEq F] (G : BCG F N) {Q : Set N}
    (hQ : Q ⊆ G.obsv) (h2 : Q.Nontrivial) :
    ∃ G' : BCG F (Option N), G'.p = G.p ∧ G'.ctrl = some '' G.ctrl ∧
      (∃ (_ : G'.obsv = some '' G.obsv) (e : G.obsv ≃ G'.obsv),
        (∀ n, (e n : Option N) = some (n : N)) ∧ G.ObsEquiv G' e) ∧
      G'.wiringOn (Sum.inr '' (some '' Q)) ≠ (G.wiringOn (Sum.inr '' Q)).embed := by
  classical
  obtain ⟨r, hr⟩ := G.exists_rank
  obtain ⟨a, ha, b, hb, hab, hle⟩ : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ r (.inr a) ≤ r (.inr b) := by
    obtain ⟨a, ha, b, hb, hab⟩ := h2
    rcases le_total (r (.inr a)) (r (.inr b)) with h | h
    · exact ⟨a, ha, b, hb, hab, h⟩
    · exact ⟨b, hb, a, ha, hab.symm, h⟩
  have hmap : ({.inr (some a)} : Finset (Node F (Option N))) =
      ({.inr a} : Finset (Node F N)).map emb := by simp [emb]
  have hin : ∀ G' : BCG F (Option N),
      G'.wiringOn (Sum.inr '' (some '' Q)) = (G.wiringOn (Sum.inr '' Q)).embed →
        (G'.edge {.inr (some a)} (some b) ↔ G.edge {.inr a} b) := by
    intro G' h
    have h1 := congrFun (congrFun (congrArg Prod.fst h) {.inr (some a)}) (some b)
    constructor
    · intro he
      obtain ⟨R, b', hR, e, hb'⟩ := h1.mp ⟨he, by simpa using ha, by simpa using hb⟩
      cases hb'
      rw [hmap] at e
      exact Finset.map_injective _ e ▸ hR.1
    · intro he
      exact (h1.mpr ⟨{.inr a}, b, ⟨he, by simpa using ha, by simpa using hb⟩, hmap, rfl⟩).1
  by_cases hE : G.edge {.inr a} b
  · refine ⟨AddNode.through G a b r hr hab hle, rfl, rfl, ⟨rfl, _, ?_,
      AddNode.obsEquiv_of_ext rfl rfl fun _ => AddNode.through_consistent⟩, fun h => ?_⟩
    · exact fun _ => rfl
    · obtain ⟨R, -, e⟩ := (hin _ h).2 hE
      unfold AddNode.redirect at e
      split_ifs at e with hR
      · simp [AddNode.m] at e
      · rw [hmap] at e
        exact hR ⟨(Finset.map_injective _ e).symm, rfl⟩
  · refine ⟨AddNode.blocked G a b r hr hab hle, rfl, rfl, ⟨rfl, _, ?_,
      AddNode.obsEquiv_of_ext rfl rfl fun _ => AddNode.blocked_consistent hE⟩, fun h => ?_⟩
    · exact fun _ => rfl
    · exact hE ((hin _ h).1 (Or.inr ⟨rfl, rfl⟩))

end CausalGraphs
