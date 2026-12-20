module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Zone

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

open scoped Classical

private lemma clip_spec (s : Set ι) (g : G) :
    ∃ y, ∀ i, b.get i y = if i ∈ s then b.get i g else 1 :=
  b.fill _ ((b.late g).mono fun i h => by split; exact h; exact one_mem _)

@[no_expose] def clip (s : Set ι) : G →* G where
  toFun g := (b.clip_spec s g).choose
  map_one' := b.ext fun i => by rw [(b.clip_spec ..).choose_spec]; simp
  map_mul' x y := b.ext fun i => by
    rw [(b.clip_spec ..).choose_spec, map_mul, map_mul, (b.clip_spec ..).choose_spec,
      (b.clip_spec ..).choose_spec]
    split <;> simp

lemma get_clip (s : Set ι) (i) (g) :
    b.get i (b.clip s g) = if i ∈ s then b.get i g else 1 := (b.clip_spec ..).choose_spec i

lemma get_clip_of_mem {i} (hi : i ∈ s) (g) :
    b.get i (b.clip s g) = b.get i g := by rw [get_clip, ite_eq_left hi]

lemma get_clip_of_notMem {i} (hi : i ∉ s) (g) :
    b.get i (b.clip s g) = 1 := by rw [get_clip, ite_eq_right hi]

lemma clip_mem (s) (g) : b.clip s g ∈ b.zone s := fun _ hi => b.get_clip_of_notMem hi g

lemma clip_of_mem {g} (h : g ∈ b.zone s) : b.clip s g = g :=
  b.ext fun i => by rw [get_clip]; split; rfl; exact (h i ‹_›).symm

lemma clip_of_disjoint (d : Disjoint s t) {g} (h : g ∈ b.zone t) : b.clip s g = 1 := by
  refine b.ext fun i => ?_
  rw [map_one,get_clip]
  split
  · exact h i (Set.disjoint_left.mp d ‹_›)
  · rfl

@[simp] lemma clip_empty (g) : b.clip ∅ g = 1 := b.ext fun _ => by simp [get_clip]
@[simp] lemma clip_univ (g) : b.clip Set.univ g = g := b.ext fun _ => by simp [get_clip]

lemma clip_clip (s t) (g) : b.clip s (b.clip t g) = b.clip (s ∩ t) g :=
  b.ext fun i => by by_cases h : i ∈ s <;> simp [get_clip,h]

lemma clip_union (d : Disjoint s t) (g) :
    b.clip (s ∪ t) g = b.clip s g * b.clip t g := by
  refine b.ext fun i => ?_
  by_cases h : i ∈ s
  · simp [get_clip,h,Set.disjoint_left.mp d h]
  simp [get_clip,h]

lemma clip_singleton (i) (g) : b.clip {i} g = b.send i (b.get i g) := by
  rw [← b.get_clip_of_mem (s := {i}) rfl, b.send_get (b.clip_mem _ _)]

lemma clip_mul_compl (s) (g) : b.clip s g * b.clip sᶜ g = g := by
  rw [← b.clip_union disjoint_compl_right, Set.union_compl_self, clip_univ]

lemma clip_tail {g} (h : g ∈ b.window s) : b.clip sᶜ g ∈ b.tail s := by
  refine ⟨b.clip_mem _ _, fun i => ?_⟩
  rw [get_clip]
  split
  · exact h i ‹_›
  exact one_mem _

lemma clip_patch (s) {g} (h : g ∈ b.patch t) : b.clip s g ∈ b.patch (s ∩ t) := by
  rw [← b.clip_of_mem h.1, clip_clip]
  refine ⟨b.clip_mem _ _, fun i => ?_⟩
  rw [get_clip]
  split
  · exact h.2 i
  exact one_mem _

lemma map_clip_patch (s t) : (b.patch t).map (b.clip s) = b.patch (s ∩ t) := by
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩; exact b.clip_patch s h
  · intro h
    exact ⟨x, b.patch_mono Set.inter_subset_right h,
      b.clip_of_mem (b.zone_mono Set.inter_subset_left h.1)⟩

lemma tendsto_clip {α : Type*} {l : Filter α} {S : α → Set ι}
    {x : α → G} {g : G} (h : ∀ i, ∀ᶠ a in l, i ∈ S a ↔ i ∈ s)
    (t : Tendsto x l (𝓝 g)) : Tendsto (fun a => b.clip (S a) (x a)) l (𝓝 (b.clip s g)) := by
  rw [b.tendsto] at *
  constructor
  · intro i
    rw [get_clip]
    split
    · exact (t.1 i).congr' ((h i).mono fun _ hi => (b.get_clip_of_mem (hi.mpr ‹_›) _).symm)
    · exact tendsto_const_nhds.congr' ((h i).mono fun _ hi =>
        (b.get_clip_of_notMem (mt hi.mp ‹_›) _).symm)
  · filter_upwards [t.2] with p hp
    rw [get_clip]; split; exact hp; exact one_mem _

@[fun_prop] lemma continuous_clip (s) : Continuous (b.clip s) :=
  continuous_iff_continuousAt.mpr fun _ => b.tendsto_clip
    (S := fun _ => s) (s := s) (fun _ => Eventually.of_forall fun _ => Iff.rfl) tendsto_id

lemma finite_clip (g) :
    Tendsto (fun s : Finset ι => b.clip s g) atTop (𝓝 g) := by
  conv_rhs => rw [← b.clip_univ g]
  exact b.tendsto_clip (fun i => (eventually_ge_atTop ({i} : Finset ι)).mono
    fun _ h => iff_of_true (h (Finset.mem_singleton_self i)) trivial) tendsto_const_nhds

lemma induct {P : G → Prop} (one : P 1)
    (send : ∀ i x, P (b.send i x))
    (mul : ∀ x y, P x → P y → P (x*y))
    (closed : IsClosed {x | P x}) (g : G) : P g := by
  refine closed.mem_of_tendsto (b.finite_clip g) (Eventually.of_forall fun s => ?_)
  change P _
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s h ih =>
    rw [Finset.coe_insert, ← Set.singleton_union, b.clip_union (by simpa), clip_singleton]
    exact mul _ _ (send ..) ih

end OAI.NumberTheory.RankCircuits.LT.Bank
