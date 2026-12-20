module

public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology

/-- Data presenting G as a restricted product of the X i. -/
structure Bank (G : Type) [Group G] [TopologicalSpace G]
    {ι : Type} (X : ι → Type) [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)] where
  get (i : ι) : G →* X i
  std (i : ι) : Subgroup (X i)
  send (i : ι) : X i →* G
  compact_std (i) : IsCompact (std i : Set (X i))
  open_std : ∀ᶠ i in cofinite, IsOpen (std i : Set (X i))
  get_send (i) (x) : get i (send i x) = x
  get_send_of_ne {i j} (h : i ≠ j) (x) : get i (send j x) = 1
  ext {g h} : (∀ i, get i g = get i h) → g = h
  fill (x : ∀ i, X i) : (∀ᶠ i in cofinite, x i ∈ std i) → ∃ g, ∀ i, get i g = x i
  tendsto' {α : Type} {l : Filter α} {f : α → G} {g : G} : Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => get i (f a)) l (𝓝 (get i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, get p.2 (f p.1) ∈ std p.2

namespace Bank
variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

attribute [simp] get_send

lemma tendsto {α : Type*} {l : Filter α} {f : α → G} {g : G} :
    Tendsto f l (𝓝 g) ↔
    (∀ i, Tendsto (fun a => b.get i (f a)) l (𝓝 (b.get i g))) ∧
    ∀ᶠ p in l ×ˢ cofinite, b.get p.2 (f p.1) ∈ b.std p.2 := by
  rw [show Tendsto f l (𝓝 g) ↔ Tendsto id (map f l) (𝓝 g) by rw [tendsto_map'_iff]; rfl,
      b.tendsto']
  simp only [tendsto_map'_iff]
  have h := prod_map_map_eq (f₁ := l) (m₁ := f) (f₂ := (cofinite : Filter ι)) (m₂ := id)
  rw [Filter.map_id] at h
  rw [h, eventually_map]
  rfl

@[fun_prop] lemma continuous_get (i) : Continuous (b.get i) :=
  continuous_iff_continuousAt.mpr fun _ => (b.tendsto.mp tendsto_id).1 i

lemma late_nhds (g : G) :
    ∀ᶠ p in 𝓝 g ×ˢ cofinite, b.get p.2 p.1 ∈ b.std p.2 :=
  (b.tendsto.mp tendsto_id).2

lemma compact_late {S : Set G} (h : IsCompact S) :
    ∀ᶠ i in cofinite, ∀ g ∈ S, b.get i g ∈ b.std i := by
  have hp : ∀ᶠ p in 𝓝ˢ S ×ˢ cofinite, b.get p.2 p.1 ∈ b.std p.2 :=
    h.mem_nhdsSet_prod_of_forall (fun g _ => b.late_nhds g)
  obtain ⟨u,hu,t,ht,hut⟩ := mem_prod_iff.mp hp
  exact mem_of_superset ht fun i hi g hg => hut (a:=(g,i)) ⟨subset_of_mem_nhdsSet hu hg,hi⟩

lemma late (g : G) : ∀ᶠ i in cofinite, b.get i g ∈ b.std i := by
  simpa using b.compact_late (isCompact_singleton (x := g))

lemma continuous_of_late {α : Type*} [TopologicalSpace α] {f : α → G}
    (h : ∀ i, Continuous (fun x => b.get i (f x)))
    (e : ∀ᶠ i in cofinite, ∀ x, b.get i (f x) ∈ b.std i) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => b.tendsto.mpr
    ⟨fun i => (h i).tendsto x, (tendsto_snd.eventually e).mono fun _ hi => hi _⟩

@[fun_prop] lemma continuous_send (i) : Continuous (b.send i) := by
  refine b.continuous_of_late (fun j => ?_) ?_
  · by_cases h : j = i
    · subst j; simp only [get_send]; exact continuous_id
    simp only [b.get_send_of_ne h]; exact continuous_const
  exact (eventually_cofinite_ne i).mono fun j h => by simp [b.get_send_of_ne h]

lemma surjective_get (i) : Function.Surjective (b.get i) := fun x => ⟨_, b.get_send i x⟩

lemma embedding_send (i) : IsEmbedding (b.send i) :=
  .of_leftInverse (b.get_send i) (b.continuous_get i) (b.continuous_send i)

/-- Product box. -/
def box (W : ∀ i, Set (X i)) : Set G := {g | ∀ i, b.get i g ∈ W i}

lemma mem_box {W : ∀ i, Set (X i)} {g : G} : g ∈ b.box W ↔ ∀ i, b.get i g ∈ W i := .rfl

lemma closed_box {W : ∀ i, Set (X i)} (h : ∀ i, IsClosed (W i)) :
    IsClosed (b.box W) := by
  rw [box, Set.ofPred_forall]
  exact isClosed_iInter fun i => (h i).preimage (b.continuous_get i)

lemma compact_box {W : ∀ i, Set (X i)} (h : ∀ i, IsCompact (W i))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ W i, x ∈ b.std i) : IsCompact (b.box W) := by
  have l (i) : CompactSpace (W i) := isCompact_iff_compactSpace.mp (h i)
  choose f hf using fun x : ∀ i, W i =>
    b.fill (fun i => x i) (e.mono fun i hi => hi _ (x i).property)
  have c : Continuous f := by
    apply b.continuous_of_late
    · simp only [hf]
      exact fun i => continuous_subtype_val.comp (continuous_apply i)
    · exact e.mono fun i hi x => by rw [hf]; exact hi _ (x i).property
  have : b.box W = Set.range f := by
    ext x
    rw [mem_box]
    refine ⟨fun hx => ⟨fun i => ⟨_,hx i⟩, b.ext fun i => hf _ i⟩, ?_⟩
    rintro ⟨y,rfl⟩ i
    rw [hf]
    exact (y i).property
  rw [this]
  exact isCompact_range c

lemma box_mem_nhds {g : G} {W : ∀ i, Set (X i)}
    (h : ∀ i, W i ∈ 𝓝 (b.get i g))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ b.std i, x ∈ W i) :
    b.box W ∈ 𝓝 g := by
  have late : ∀ᶠ p in 𝓝 g ×ˢ cofinite, b.get p.2 p.1 ∈ W p.2 := by
    filter_upwards [b.late_nhds g, tendsto_snd.eventually e] with _ m l using l _ m
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp late
  have l : ∀ᶠ x in 𝓝 g, ∀ i ∈ tᶜ, b.get i x ∈ W i :=
    (eventually_all_finite (show tᶜ.Finite from ht)).mpr
      (fun i _ => (b.continuous_get i).tendsto g (h i))
  filter_upwards [hs,l] with x hx hx' i
  by_cases hi : i ∈ t
  · exact hst (a := (x,i)) ⟨hx,hi⟩
  exact hx' i hi

lemma open_box {W : ∀ i, Set (X i)}
    (h : ∀ i, IsOpen (W i))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ b.std i, x ∈ W i) :
    IsOpen (b.box W) :=
  isOpen_iff_mem_nhds.mpr fun _ hg => b.box_mem_nhds (fun i => (h i).mem_nhds (hg i)) e

lemma basis_box (g : G) : (𝓝 g).HasBasis
    (fun W => (∀ i, W i ∈ 𝓝 (b.get i g)) ∧ ∀ᶠ i in cofinite, W i = (b.std i : Set (X i))) b.box := by
  classical
  rw [hasBasis_iff]
  intro S
  refine ⟨fun h => ?_, ?_⟩
  · let T := {i | (b.std i : Set (X i)) ∈ 𝓝 (b.get i g)}
    have t : T ∈ cofinite := by
      filter_upwards [b.late g,b.open_std] with i hg hi using hi.mem_nhds hg
    let U := {x | ∀ i ∈ T, b.get i x ∈ b.std i}
    let p (x : G) := fun i => b.get i x
    let L := comap p (𝓝 (p g)) ⊓ 𝓟 U
    have tp : Tendsto p L (𝓝 (p g)) := tendsto_comap.mono_left inf_le_left
    have l : L ≤ 𝓝 g := tendsto_id'.mp <| b.tendsto.mpr
      ⟨tendsto_pi_nhds.mp tp, mem_prod_iff.mpr
        ⟨U,mem_inf_of_right (mem_principal_self _),T,t,fun _ h => h.1 _ h.2⟩⟩
    obtain ⟨V,hv,v⟩ := mem_comap.mp (mem_inf_principal.mp (l h))
    rw [nhds_pi] at hv
    obtain ⟨I,fi,W,w,i⟩ := Filter.mem_pi.mp hv
    let W' (j) := {x | (j ∈ T → x ∈ b.std j) ∧ (j ∈ I → x ∈ W j)}
    refine ⟨W',⟨fun j => ?_, ?_⟩, fun x hx => ?_⟩
    · by_cases hj : j ∈ T
      · filter_upwards [show (b.std j : Set (X j)) ∈ _ from hj, w j]
          with _ a c using ⟨fun _ => a,fun _ => c⟩
      · filter_upwards [w j] with _ c using ⟨fun u => (hj u).elim,fun _ => c⟩
    · filter_upwards [t, (show ∀ᶠ j in cofinite, j ∉ I by simpa using fi)]
        with j a c
      ext
      simp [W',a,c]
    · exact v (show p x ∈ V from i (fun j hj => (hx j).2 hj)) (fun j hj => (hx j).1 hj)
  · rintro ⟨W,⟨w,t⟩,s⟩
    exact mem_of_superset (b.box_mem_nhds w (t.mono fun _ e => by rw [e]; exact fun _ => id)) s

lemma compact_of_closed {S : Set G} (h : IsClosed S)
    (c : ∀ i, IsCompact (closure (b.get i '' S)))
    (e : ∀ᶠ i in cofinite, ∀ x ∈ S, b.get i x ∈ b.std i)
    [∀ i, T2Space (X i)] : IsCompact S := by
  have cp := b.compact_box c (e.mono fun i hi x hx =>
    closure_minimal (Set.image_subset_iff.mpr hi) (b.compact_std i).isClosed hx)
  exact cp.of_isClosed_subset h (fun g hg _ => subset_closure ⟨g,hg,rfl⟩)

end Bank
end OAI.NumberTheory.RankCircuits.LT
