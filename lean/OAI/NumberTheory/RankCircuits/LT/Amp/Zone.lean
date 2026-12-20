module

public import OAI.NumberTheory.RankCircuits.LT.Amp.BankDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

def grid (H : ∀ i, Subgroup (X i)) : Subgroup G where
  carrier := b.box (fun i => H i)
  mul_mem' hx hy i := by rw [map_mul]; exact mul_mem (hx i) (hy i)
  one_mem' i := by rw [map_one]; exact one_mem _
  inv_mem' hx i := by rw [map_inv]; exact inv_mem (hx i)

lemma mem_grid {H : ∀ i, Subgroup (X i)} {x} : x ∈ b.grid H ↔ ∀ i, b.get i x ∈ H i := .rfl

/-- Subgroup supported on s. -/
def zone (s : Set ι) : Subgroup G where
  carrier := {x | ∀ i, i ∉ s → b.get i x = 1}
  mul_mem' hx hy i h := by rw [map_mul, hx i h, hy i h, one_mul]
  one_mem' _ _ := map_one _
  inv_mem' hx i h := by rw [map_inv, hx i h, inv_one]

/-- Subgroup standard away from s. -/
def window (s : Set ι) : Subgroup G where
  carrier := {x | ∀ i, i ∉ s → b.get i x ∈ b.std i}
  mul_mem' hx hy i h := by rw [map_mul]; exact mul_mem (hx i h) (hy i h)
  one_mem' _ _ := by rw [map_one]; exact one_mem _
  inv_mem' hx i h := by rw [map_inv]; exact inv_mem (hx i h)

/-- Subgroup supported on s and standard everywhere. -/
def patch (s : Set ι) : Subgroup G := b.zone s ⊓ b.grid b.std

abbrev tail (s : Set ι) := b.patch sᶜ

lemma mem_zone {x} : x ∈ b.zone s ↔ ∀ i, i ∉ s → b.get i x = 1 := .rfl
lemma mem_window {x} : x ∈ b.window s ↔ ∀ i, i ∉ s → b.get i x ∈ b.std i := .rfl
lemma mem_patch {x} : x ∈ b.patch s ↔ x ∈ b.zone s ∧ ∀ i, b.get i x ∈ b.std i := .rfl
lemma mem_tail {x} : x ∈ b.tail s ↔
    (∀ i ∈ s, b.get i x = 1) ∧ ∀ i, b.get i x ∈ b.std i := by simp [mem_patch, mem_zone]

lemma zone_mono (h : s ⊆ t) : b.zone s ≤ b.zone t :=
  fun _ hx i hi => hx i (mt (@h _) hi)
lemma window_mono (h : s ⊆ t) : b.window s ≤ b.window t :=
  fun _ hx i hi => hx i (mt (@h _) hi)
lemma patch_mono (h : s ⊆ t) : b.patch s ≤ b.patch t :=
  fun _ hx => ⟨b.zone_mono h hx.1,hx.2⟩

lemma zone_le_window (s) : b.zone s ≤ b.window s :=
  fun _ hx i hi => by rw [hx i hi]; exact one_mem _
lemma patch_le_zone (s) : b.patch s ≤ b.zone s := inf_le_left
lemma patch_le_window (s t) : b.patch s ≤ b.window t := fun _ hx i _ => hx.2 i

lemma commute (h : Disjoint s t) {g k} (hg : g ∈ b.zone s) (hk : k ∈ b.zone t) :
    Commute g k := by
  refine b.ext (fun i => ?_)
  by_cases hi : i ∈ s
  · simp [hk i (Set.disjoint_left.mp h hi)]
  simp [hg i hi]

lemma send_mem {i} (hi : i ∈ s) (x) : b.send i x ∈ b.zone s :=
  fun j hj => b.get_send_of_ne (fun (e : j = i) => hj (e ▸ hi)) x

lemma send_mem_patch {i} (hi : i ∈ s) {x} (hx : x ∈ b.std i) : b.send i x ∈ b.patch s := by
  refine ⟨b.send_mem hi _,fun j => ?_⟩
  by_cases e : j = i
  · subst j; simpa
  simp [b.get_send_of_ne e]

lemma commute_send {i j} (h : i ≠ j) (x y) : Commute (b.send i x) (b.send j y) :=
  b.commute (s := {i}) disjoint_compl_right (b.send_mem (s := {i}) rfl x) (b.send_mem (s := {i}ᶜ) h.symm y)

@[simp] lemma zone_univ : b.zone Set.univ = ⊤ := by ext; simp [mem_zone]
@[simp] lemma window_univ : b.window Set.univ = ⊤ := by ext; simp [mem_window]

@[simp] lemma zone_empty : b.zone ∅ = ⊥ :=
  bot_unique fun _ hx => Subgroup.mem_bot.mpr (b.ext fun i => by simp [hx i (by simp)])
@[simp] lemma patch_empty : b.patch ∅ = ⊥ := by simp [patch]

lemma window_empty : b.window ∅ = b.patch Set.univ := by ext; simp [mem_window, mem_patch]

lemma send_get {i} {g} (h : g ∈ b.zone {i}) : b.send i (b.get i g) = g := by
  refine b.ext fun j => ?_
  by_cases e : j = i
  · subst j; simp
  rw [b.get_send_of_ne e, h j e]

lemma zone_singleton (i) : b.zone {i} = (b.send i).range := by
  ext x
  refine ⟨fun h => ⟨_,b.send_get h⟩, ?_⟩
  rintro ⟨y,rfl⟩; exact b.send_mem (s := {i}) rfl y

lemma patch_singleton (i) : b.patch {i} = (b.std i).map (b.send i) := by
  ext x
  refine ⟨fun h => ⟨_,h.2 i,b.send_get h.1⟩, ?_⟩
  rintro ⟨y,hy,rfl⟩; exact b.send_mem_patch (s := {i}) rfl hy

lemma window_box (s) :
    (b.window s : Set G) = b.box (fun i => {x | i ∉ s → x ∈ b.std i}) := rfl

lemma open_window (h : ∀ i, i ∉ s → IsOpen (b.std i : Set (X i))) :
    IsOpen (b.window s : Set G) := by
  rw [b.window_box]
  refine b.open_box (fun i => ?_) (Eventually.of_forall fun _ _ hx _ => hx)
  by_cases hi : i ∈ s
  · simp [hi]
  simpa [hi] using h i hi

lemma closed_window [∀ i, T2Space (X i)] (s) : IsClosed (b.window s : Set G) := by
  rw [b.window_box]
  refine b.closed_box (fun i => ?_)
  by_cases hi : i ∈ s
  · simp [hi]
  simpa [hi] using (b.compact_std i).isClosed

lemma closed_zone [∀ i, T1Space (X i)] (s) : IsClosed (b.zone s : Set G) := by
  change IsClosed (b.box (fun i => {x | i ∉ s → x = 1}))
  refine b.closed_box fun i => ?_
  by_cases hi : i ∈ s
  · simp [hi]
  simp [hi]

lemma compact_patch (s) : IsCompact (b.patch s : Set G) := by
  have : (b.patch s : Set G) = b.box (fun i => {x | (i ∉ s → x = 1) ∧ x ∈ b.std i}) := by
    ext; simp [mem_patch, mem_zone, mem_box, forall_and]
  rw [this]
  refine b.compact_box (fun i => ?_) (Eventually.of_forall fun _ _ hx => hx.2)
  by_cases hi : i ∈ s
  · simpa [hi] using b.compact_std i
  convert isCompact_singleton (x := (1 : X i))
  ext
  simp [hi]
  rintro rfl; exact one_mem _

lemma closedEmbedding_send [∀ i, T1Space (X i)] (i) : IsClosedEmbedding (b.send i) := by
  refine ⟨b.embedding_send i,?_⟩
  have := b.closed_zone {i}
  rw [b.zone_singleton] at this
  exact this

lemma eventually_outside {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∀ᶠ s : Finset ι in atTop, ∀ i ∉ s, P i := by
  have f := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop f.toFinset] with s hs i hi
  by_contra hn
  exact hi (hs (f.mem_toFinset.mpr hn))

lemma eventually_open_window :
    ∀ᶠ s : Finset ι in atTop, IsOpen (b.window s : Set G) :=
  (eventually_outside b.open_std).mono fun _ => b.open_window

lemma eventually_window {S : Set G} (h : IsCompact S) :
    ∀ᶠ s : Finset ι in atTop, S ⊆ b.window s :=
  (eventually_outside (b.compact_late h)).mono fun _ hs _ hx i hi => hs i hi _ hx

lemma eventually_tail {S : Set G} (h : S ∈ 𝓝 (1 : G)) :
    ∀ᶠ s : Finset ι in atTop, (b.tail s : Set G) ⊆ S := by
  obtain ⟨W,⟨w,e⟩,u⟩ := (b.basis_box _).mem_iff.mp h
  filter_upwards [eventually_outside e] with s hs g hg
  obtain ⟨a,c⟩ := b.mem_tail.mp hg
  refine u (fun i => ?_)
  by_cases hi : i ∈ s
  · rw [a i hi, ← map_one (b.get i)]
    exact mem_of_mem_nhds (w i)
  rw [hs i hi]; exact c i

end OAI.NumberTheory.RankCircuits.LT.Bank
