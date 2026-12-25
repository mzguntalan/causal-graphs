import CausalGraphs.Chapter1.WellDefined

/-! Chapter 2, Layering. Only the component construction forgets arc directions. -/
namespace CausalGraphs.BCG

variable {F N : Type*} [Fintype F] [Fintype N] (G : BCG F N)

/-- def:c2-separated. Equivalence closure gives weak connectivity. -/
def component (v : Node F N) : Set (Node F N) :=
  {u | Relation.EqvGen (dep G.edge G.block) v u}

def graphicalSeparation := Set.range G.component

theorem componentSelf (v : Node F N) : v ∈ G.component v :=
  Relation.EqvGen.refl v

theorem componentOfMem {V : Set (Node F N)} (hV : V ∈ G.graphicalSeparation)
    {v : Node F N} (hv : v ∈ V) : V = G.component v := by
  obtain ⟨u, rfl⟩ := hV
  have e := Relation.EqvGen.equivalence (dep G.edge G.block)
  exact Set.ext fun _ => ⟨fun h => e.trans (e.symm hv) h, fun h => e.trans hv h⟩

theorem separationPartition (v : Node F N) :
    ∃! V ∈ G.graphicalSeparation, v ∈ V := by
  exact ⟨G.component v, ⟨⟨v, rfl⟩, G.componentSelf v⟩,
    fun _ h => G.componentOfMem h.1 h.2⟩

variable {V : Set (Node F N)}

theorem sourceInComponent (hV : V ∈ G.graphicalSeparation) {u v : Node F N}
    (hv : v ∈ V) (hu : dep G.edge G.block u v) : u ∈ V := by
  rw [G.componentOfMem hV hv]
  exact (Relation.EqvGen.equivalence _).symm (Relation.EqvGen.rel u v hu)

/-- Directed paths of exactly k arcs, starting at f. Acyclicity excludes repeats. -/
def fromFundamental (f : F) : ℕ → Node F N → Prop
  | 0, v => v = .inl f
  | k + 1, v => ∃ u, fromFundamental f k u ∧ dep G.edge G.block u v

/-- lem:c2-layer-ancestor -/
theorem fundamentalPath (hV : V ∈ G.graphicalSeparation) {v : Node F N} (hv : v ∈ V) :
    ∃ f : F, Sum.inl f ∈ V ∧ ∃ k, G.fromFundamental f k v := by
  induction v using G.dep_wf.induction with
  | _ v ih =>
    cases v with
    | inl f => exact ⟨f, hv, 0, rfl⟩
    | inr b =>
      obtain ⟨S, he⟩ := G.has_parent b
      obtain ⟨a, ha⟩ := G.edge_nonempty S b he
      have arc : dep G.edge G.block a (.inr b) := .inl ⟨S, he, ha⟩
      obtain ⟨f, hf, k, hk⟩ := ih a arc (G.sourceInComponent hV hv arc)
      exact ⟨f, hf, k + 1, a, hk, arc⟩

theorem componentFundamental (hV : V ∈ G.graphicalSeparation) :
    ∃ f : F, Sum.inl f ∈ V := by
  obtain ⟨v, rfl⟩ := hV
  obtain ⟨f, hf, _⟩ := G.fundamentalPath ⟨v, rfl⟩ (G.componentSelf v)
  exact ⟨f, hf⟩

/-- def:c2-layering. Exclude every previously assigned node. -/
def layer (V : Set (Node F N)) : ℕ → Set (Node F N)
  | 0 => V ∩ Set.range Sum.inl
  | k + 1 => {v | v ∈ V ∧ (∃ u ∈ layer V k, dep G.edge G.block u v) ∧
      ∀ j, j ≤ k → v ∉ layer V j}
termination_by k => k
decreasing_by all_goals omega

def layering (V : Set (Node F N)) (k : {k : ℕ // (G.layer V k).Nonempty}) :=
  G.layer V k.val

theorem layerPath {k : ℕ} {v : Node F N} (hv : v ∈ G.layer V k) :
    v ∈ V ∧ ∃ f, G.fromFundamental f k v := by
  induction k generalizing v with
  | zero =>
    rw [layer] at hv
    obtain ⟨h, f, rfl⟩ := hv
    exact ⟨h, f, rfl⟩
  | succ k ih =>
    rw [layer] at hv
    obtain ⟨h, ⟨u, hu, arc⟩, _⟩ := hv
    obtain ⟨_, f, hf⟩ := ih hu
    exact ⟨h, f, u, hf, arc⟩

theorem layerBy (hV : V ∈ G.graphicalSeparation) {v : Node F N} (hv : v ∈ V)
    {f : F} {k : ℕ} (path : G.fromFundamental f k v) :
    ∃ j ≤ k, v ∈ G.layer V j := by
  induction k generalizing v with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    rw [layer]
    exact ⟨hv, f, Eq.symm path⟩
  | succ k ih =>
    obtain ⟨u, h, arc⟩ := path
    obtain ⟨j, hj, hu⟩ := ih (G.sourceInComponent hV hv arc) h
    by_cases old : ∃ i ≤ j, v ∈ G.layer V i
    · obtain ⟨i, hi, hmem⟩ := old
      exact ⟨i, by omega, hmem⟩
    · refine ⟨j + 1, by omega, ?_⟩
      rw [layer]
      exact ⟨hv, ⟨u, hu, arc⟩, fun i hi hmem => old ⟨i, hi, hmem⟩⟩

theorem layerMinimal {v : Node F N} {k j : ℕ} (hk : v ∈ G.layer V k)
    (hj : v ∈ G.layer V j) : k ≤ j := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [layer] at hk
    exact Nat.lt_of_not_ge fun h => hk.2.2 j h hj

/-- lem:c2-layer-partition. Every node belongs to exactly one nonempty layer. -/
theorem layerPartition (hV : V ∈ G.graphicalSeparation) (v : Node F N) :
    v ∈ V ↔ ∃! k, v ∈ G.layering V k := by
  constructor
  · intro hv
    obtain ⟨_, _, _, path⟩ := G.fundamentalPath hV hv
    obtain ⟨k, _, hk⟩ := G.layerBy hV hv path
    refine ⟨⟨k, v, hk⟩, hk, fun j hj => Subtype.ext ?_⟩
    exact le_antisymm (G.layerMinimal hj hk) (G.layerMinimal hk hj)
  · rintro ⟨k, hk, _⟩
    exact (G.layerPath hk).1

/-- lem:c2-layer-partition. Minimum over paths from all fundamental nodes. -/
theorem layerShortest (hV : V ∈ G.graphicalSeparation) {v : Node F N} (hv : v ∈ V)
    (k : ℕ) : v ∈ G.layer V k ↔ IsLeast {j | ∃ f, G.fromFundamental f j v} k := by
  constructor
  · intro hk
    refine ⟨(G.layerPath hk).2, ?_⟩
    rintro j ⟨f, path⟩
    obtain ⟨i, hi, hm⟩ := G.layerBy hV hv path
    exact le_trans (G.layerMinimal hk hm) hi
  · rintro ⟨⟨f, path⟩, least⟩
    obtain ⟨i, hi, hm⟩ := G.layerBy hV hv path
    have he : i = k := le_antisymm hi (least (G.layerPath hm).2)
    exact he ▸ hm

end CausalGraphs.BCG
