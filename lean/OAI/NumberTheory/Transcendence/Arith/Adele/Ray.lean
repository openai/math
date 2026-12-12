module

public import OAI.NumberTheory.Transcendence.Arith.Adele.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Relative
public import OAI.NumberTheory.Transcendence.Arith.Places
public import OAI.NumberTheory.Transcendence.Arith.SUnit

/-!
# Boxes, S-units and generation

Boxes are a basis; open subgroups of the ideles have full-level tails.
Single-place generation; generation away from any finite set, mod the diagonal.
Finite S-ideles plus the diagonal will also generate when S is large enough;
we define the clearing condition here and prove its existence separately by
the finiteness of the ideal class group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace RProd

open RestrictedProduct

variable {ι : Type*} {X : ι → Type*} {A : (i : ι) → Set (X i)}

def pi (U : (i : ι) → Set (X i)) : Set (Πʳ i, [X i, A i]) := {x | ∀ i, x i ∈ U i}

variable [∀ i, TopologicalSpace (X i)] {U : (i : ι) → Set (X i)}
    {x : Πʳ i, [X i, A i]}

lemma mem_nhds_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, U i ∈ 𝓝 (x i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    pi U ∈ 𝓝 x := by
  obtain ⟨hc, S, hs, hx⟩ := (tendsto_iff ha).mp (tendsto_id (x := 𝓝 x))
  let T := S ∩ {i | A i ⊆ U i}
  have ht : Tᶜ.Finite := inter_mem hs he
  have hu : ∀ᶠ y in 𝓝 x, ∀ i ∈ Tᶜ, y i ∈ U i :=
    (eventually_all_finite ht).mpr fun i _ => hc i (hU i)
  filter_upwards [hx, hu] with y hy hu' i
  by_cases hi : i ∈ T
  · exact hi.2 (hy i hi.1)
  exact hu' i hi

lemma isOpen_pi (ha : ∀ i, IsOpen (A i))
    (hU : ∀ i, IsOpen (U i)) (he : ∀ᶠ i in cofinite, A i ⊆ U i) :
    IsOpen (pi U : Set (Πʳ i, [X i, A i])) :=
  isOpen_iff_mem_nhds.mpr fun _ hx => mem_nhds_pi ha (fun i => (hU i).mem_nhds (hx i)) he

lemma exists_pi (ha : ∀ i, IsOpen (A i)) {s : Set (Πʳ i, [X i, A i])} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ i, U i ∈ 𝓝 (x i)) ∧ (∀ᶠ i in cofinite, U i = A i) ∧ pi U ⊆ s := by
  let S := {i | x i ∈ A i}
  let x' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨x, fun _ hi => hi⟩
  have h : cofinite ≤ 𝓟 S := le_principal_iff.mpr x.2
  have h' : inclusion X A h ⁻¹' s ∈ 𝓝 x' := (continuous_inclusion h).tendsto x' hs
  rw [isEmbedding_coe_of_principal.isInducing.nhds_eq_comap, nhds_pi, mem_comap] at h'
  obtain ⟨t, ht, hts⟩ := h'
  obtain ⟨I, hI, u, hu, hut⟩ := Filter.mem_pi.mp ht
  let U i := {y | (i ∈ S → y ∈ A i) ∧ (i ∈ I → y ∈ u i)}
  refine ⟨U, fun i => ?_, ?_, fun y hy => ?_⟩
  · dsimp only [U]
    refine inter_mem ?_ (mem_of_superset (hu i) (fun _ h' _ => h'))
    by_cases hi : i ∈ S
    · exact mem_of_superset ((ha i).mem_nhds hi) (fun _ ha' _ => ha')
    exact mem_of_superset univ_mem (fun _ _ hi' => (hi hi').elim)
  · have : Iᶜ ∈ cofinite := by simpa
    filter_upwards [le_principal_iff.mp h, this] with i hi hi'
    ext
    simp [U, hi, show i ∉ I from hi']
  · let y' : Πʳ i, [X i, A i]_[𝓟 S] := ⟨y, fun i hi => (hy i).1 hi⟩
    exact @hts y' (hut fun i => (hy i).2)

lemma isCompact_pi (ha : ∀ i, IsOpen (A i)) (hU : ∀ i, IsCompact (U i))
    (he : ∀ᶠ i in cofinite, U i ⊆ A i) :
    IsCompact (pi U : Set (Πʳ i, [X i, A i])) := by
  have (i : ι) : CompactSpace (U i) := isCompact_iff_compactSpace.mp (hU i)
  let f (y : Π i, U i) : Πʳ i, [X i, A i] :=
    ⟨fun i => y i, he.mono fun i hi => hi (y i).2⟩
  have hc : Continuous f :=
    continuous_iff_continuousAt.mpr fun _ => (tendsto_iff ha).mpr
      ⟨fun i => (continuous_subtype_val.comp (continuous_apply i)).tendsto _,
        _, he, .of_forall fun y i hi => hi (y i).2⟩
  have hr : Set.range f = pi U := by
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩ i; exact (y i).2
    exact fun y hy => ⟨fun i => ⟨y i, hy i⟩, rfl⟩
  exact hr ▸ isCompact_range hc

end RProd

namespace Adele

def pi (U : ∀ v : Place K, Set v.Completion) : Set (Adele K) := RProd.pi U

variable {U : ∀ v : Place K, Set v.Completion}

lemma mem_pi (x : Adele K) : x ∈ pi U ↔ ∀ v, x v ∈ U v := Iff.rfl

lemma pi_mem_nhds {x : Adele K}
    (h : ∀ v, U v ∈ 𝓝 (x v)) (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    pi U ∈ 𝓝 x :=
  RProd.mem_nhds_pi Place.isOpen_subring h he

lemma exists_pi {x : Adele K} {s : Set (Adele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subring : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subring hs

lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subring : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subring h he

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subring h he

end Adele

namespace Idele

def pi (U : ∀ v : Place K, Set v.Completionˣ) : Set (Idele K) := RProd.pi U

variable {U : ∀ v : Place K, Set v.Completionˣ}

lemma mem_pi (x : Idele K) : x ∈ pi U ↔ ∀ v, x v ∈ U v := Iff.rfl

lemma pi_mem_nhds {x : Idele K}
    (h : ∀ v, U v ∈ 𝓝 (x v)) (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    pi U ∈ 𝓝 x :=
  RProd.mem_nhds_pi Place.isOpen_subgroup h he

lemma exists_pi {x : Idele K} {s : Set (Idele K)} (hs : s ∈ 𝓝 x) :
    ∃ U, (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ᶠ v in cofinite, U v = (v.subgroup : Set _)) ∧ pi U ⊆ s :=
  RProd.exists_pi Place.isOpen_subgroup hs

lemma isOpen_pi (h : ∀ v, IsOpen (U v))
    (he : ∀ᶠ v in cofinite, (v.subgroup : Set _) ⊆ U v) :
    IsOpen (pi U) := RProd.isOpen_pi Place.isOpen_subgroup h he

lemma isCompact_pi (h : ∀ v, IsCompact (U v))
    (he : ∀ᶠ v in cofinite, U v ⊆ (v.subgroup : Set _)) :
    IsCompact (pi U) := RProd.isCompact_pi Place.isOpen_subgroup h he

end Idele

namespace Idele

variable {v : Place K} {x : Idele K} {U : ∀ v : Place K, Subgroup v.Completionˣ}
    {H : Subgroup (Idele K)}

def box (V : ∀ v : Place K, Subgroup v.Completionˣ) : Subgroup (Idele K) where
  carrier := pi fun v => V v
  one_mem' := fun v => (V v).one_mem
  mul_mem' hx hy v := (V v).mul_mem (hx v) (hy v)
  inv_mem' hx v := (V v).inv_mem (hx v)

lemma mem_box : x ∈ box U ↔ ∀ v, x v ∈ U v := Iff.rfl

lemma box_mono : Monotone (box (K := K)) :=
  fun _ _ h _ hx v => h v (hx v)

lemma single_mem_box {y : v.Completionˣ} : single v y ∈ box U ↔ y ∈ U v := by
  constructor
  · intro h; simpa using h v
  intro h w
  rcases eq_or_ne w v with rfl | hne
  · simpa
  simp [single_ne hne]

lemma isOpen_box (h : ∀ w, IsOpen (U w : Set w.Completionˣ)) (he : ∀ᶠ w in cofinite, w.subgroup ≤ U w) :
    IsOpen (box U : Set (Idele K)) := isOpen_pi h he

lemma prod_single_apply (s : Finset (Place K)) (x : ∀ v : Place K, v.Completionˣ)
    (w : Place K) :
    (∏ v ∈ s, single v (x v)) w = if w ∈ s then x w else 1 := by
  rw [prod_apply]
  split
  · rw [Finset.prod_eq_single_of_mem w ‹_› (by intro a _ h; simp [single_ne h.symm]),
      single_same]
  · apply Finset.prod_eq_one
    exact fun a ha => single_ne (by rintro rfl; contradiction) _

lemma hasProd_single (x : Idele K) : HasProd (fun w => single w (x w)) x := by
  change Tendsto _ atTop (𝓝 x)
  refine tendsto_iff.mpr ⟨fun w => ?_, _, x.2, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({w} : Finset (Place K))] with s hs
    rw [prod_single_apply, ite_eq_left (hs (by simp))]
  · exact .of_forall fun s w hw => by rw [prod_single_apply]; split; exact hw; simp

lemma mem_of_single (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, single w (x w) ∈ H) : x ∈ H :=
  hH.mem_of_tendsto (hasProd_single x) (.of_forall fun _ => H.prod_mem (fun w _ => hx w))

lemma box_le (hH : IsClosed (H : Set (Idele K)))
    (hx : ∀ w, U w ≤ H.comap (single w)) : box U ≤ H :=
  fun _ hy => mem_of_single hH (fun w => hx w (hy w))

lemma hom_ext {G : Type*} [CommMonoid G] [TopologicalSpace G] [T2Space G]
    {f g : Idele K →* G} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ w y, f (single w y) = g (single w y)) : f = g := by
  apply MonoidHom.ext
  intro x
  refine ((hasProd_single x).map f hf).unique ?_
  simpa only [Function.comp_def, h] using (hasProd_single x).map g hg

lemma eventually_single_le (hH : IsOpen (H : Set (Idele K))) :
    ∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w) := by
  obtain ⟨V, hV, he, hVH⟩ := exists_pi (hH.mem_nhds H.one_mem)
  filter_upwards [he] with w hw y hy
  apply hVH
  intro v
  rcases eq_or_ne v w with rfl | hne
  · rw [single_same, hw]
    exact hy
  rw [single_ne hne]
  exact mem_of_mem_nhds (hV v)

lemma isOpen_iff_single : IsOpen (H : Set (Idele K)) ↔
    IsClosed (H : Set (Idele K)) ∧
    (∀ w, IsOpen (H.comap (single w) : Set w.Completionˣ)) ∧
    (∀ᶠ w in cofinite, w.subgroup ≤ H.comap (single w)) := by
  constructor
  · exact fun h => ⟨H.isClosed_of_isOpen h,
      fun w => h.preimage (continuous_single w), eventually_single_le h⟩
  · rintro ⟨hc, ho, he⟩
    exact H.isOpen_of_mem_nhds (mem_of_superset
      ((isOpen_box ho he).mem_nhds (box _).one_mem)
      (box_le hc (fun _ => le_rfl)))

/-! ### Block coordinates -/

variable {S : Set (Place K)}

def block (S : Set (Place K)) : Idele K →* ((v : S) → v.val.Completionˣ) where
  toFun y w := y w
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma block_apply (y : Idele K) (w : S) : block S y w = y w := rfl

lemma continuous_block (S : Set (Place K)) : Continuous (block S) :=
  continuous_pi fun w => continuous_eval w.val

lemma denseRange_diag (hS : S.Finite) : DenseRange ((block S).comp diag) := by
  have := hS.fintype
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  rcases isEmpty_or_nonempty S with h | ⟨⟨w⟩⟩
  · exact ⟨y, hy, 1, Subsingleton.elim _ _⟩
  let f (z : (w : S) → w.val.Completionˣ) (w : S) := (z w : w.val.Completion)
  have hf : IsOpenMap f := IsOpenMap.piMap (f := fun v : S => @Units.val v.val.Completion _)
    (fun _ => Units.isOpenEmbedding_val.isOpenMap) (by simp)
  obtain ⟨a, z, hz, he⟩ := (Place.denseRange_algebraMap_pi (v := fun v : S => v.val)
    Subtype.val_injective).exists_mem_open (hf s hs) ⟨f y, y, hy, rfl⟩
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at he
    exact (z w).ne_zero (congrFun he w)
  exact ⟨z, hz, Units.mk0 a ha, funext fun v => Units.ext (congrFun he.symm v)⟩

/-- Inclusion of a finite block. -/
def packs (S : Set (Place K)) (hS : S.Finite) :
    ((v : S) → v.val.Completionˣ) →* Idele K where
  toFun y := ⟨fun w => if hw : w ∈ S then y ⟨w, hw⟩ else 1, by
    filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw
    simp [show w ∉ S from hw]⟩
  map_one' := ext fun w => by change (if _ : w ∈ S then (1 : w.Completionˣ) else 1) = 1; split <;> rfl
  map_mul' y z := ext fun w => by
    change (if h : w ∈ S then y ⟨w, h⟩ * z ⟨w, h⟩ else (1 : w.Completionˣ)) =
      (if h : w ∈ S then y ⟨w, h⟩ else (1 : w.Completionˣ)) *
        (if h : w ∈ S then z ⟨w, h⟩ else (1 : w.Completionˣ))
    split
    · rfl
    · simp

section

variable (hS : S.Finite) (y : (v : S) → v.val.Completionˣ)

lemma packs_of_mem (hv : v ∈ S) : packs S hS y v = y ⟨v, hv⟩ := dite_eq_left hv
lemma packs_of_notMem (hv : v ∉ S) : packs S hS y v = 1 := dite_eq_right hv

@[simp] lemma block_packs : block S (packs S hS y) = y := funext fun w => packs_of_mem hS y w.property

lemma block_surjective (hS : S.Finite) : Function.Surjective (block S) :=
  fun z => ⟨_, block_packs hS z⟩

lemma continuous_packs : Continuous (packs S hS) := by
  apply continuous_of_eventually
  · intro w
    by_cases hw : w ∈ S
    · simp only [packs_of_mem _ _ hw]; exact continuous_apply _
    · simp only [packs_of_notMem _ _ hw]; exact continuous_const
  · filter_upwards [show Sᶜ ∈ cofinite by simpa] with w hw z
    rw [packs_of_notMem _ _ hw]; exact w.subgroup.one_mem

include hS in
lemma isOpenMap_block : IsOpenMap (block S) := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one, Filter.le_map_iff]
  intro U hU
  have : (packs S hS) ⁻¹' U ∈ 𝓝 1 :=
    (continuous_packs hS).tendsto 1 (by simpa)
  exact mem_of_superset this (fun z hz => ⟨_, hz, block_packs hS z⟩)

end

lemma ker_block_le (hH : IsClosed (H : Set (Idele K)))
    (hs : ∀ w ∉ S, (single w).range ≤ H) : (block S).ker ≤ H := by
  intro y hy
  refine mem_of_single hH (fun w => ?_)
  by_cases hw : w ∈ S
  · have : y w = 1 := congrFun (show block S y = 1 from hy) ⟨w, hw⟩
    rw [this, map_one]
    exact H.one_mem
  exact hs w hw ⟨_, rfl⟩

lemma eq_top (hH : IsClosed (H : Set (Idele K))) (hd : diag.range ≤ H)
    (hs : ∀ᶠ w in cofinite, (single w).range ≤ H) : H = ⊤ := by
  let S : Set (Place K) := {w | ¬(single w).range ≤ H}
  have hS : S.Finite := hs
  have he : (H.map (block S)).comap (block S) = H :=
    Subgroup.comap_map_eq_self (ker_block_le hH (fun _ hw => not_not.mp hw))
  have hc : IsClosed (H.map (block S) : Set ((v : S) → v.val.Completionˣ)) := by
    apply ((isOpenMap_block hS).isQuotientMap (continuous_block S)
      (block_surjective hS)).isClosed_preimage.mp
    change IsClosed ((H.map (block S)).comap (block S) : Set (Idele K))
    rwa [he]
  rw [← he]
  apply top_unique
  intro y _
  apply closure_minimal _ hc (denseRange_diag hS (block S y))
  rintro _ ⟨a, rfl⟩
  exact ⟨diag a, hd ⟨a, rfl⟩, rfl⟩

lemma mem_subgroup_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ} :
    v.ord y = 0 ↔ y ∈ (Place.fin v).subgroup := by
  simp [FinPlace.ord_eq_iff]

lemma single_range_le_of_ord {v : FinPlace K} {y : (Place.fin v).Completionˣ}
    (huge : (Place.fin v).subgroup ≤ H.comap (single (.fin v)))
    (ho : v.ord y = 1) (hy : single (.fin v) y ∈ H) :
    (single (.fin v)).range ≤ H := by
  rintro _ ⟨z, rfl⟩
  have hy' : single (.fin v) (y ^ v.ord z) ∈ H := by
    rw [map_zpow]; exact H.zpow_mem hy _
  rw [← div_mul_cancel (single (.fin v) z) (single (.fin v) (y ^ v.ord z))]
  refine H.mul_mem ?_ hy'
  rw [← map_div]
  apply huge
  rw [← mem_subgroup_ord]
  change v.ordHom (z / y ^ v.ord z) = 1
  rw [map_div, div_eq_one, map_zpow, show v.ordHom y = Multiplicative.ofAdd 1 from ho]
  apply Multiplicative.toAdd.injective
  simp
  rfl

lemma eq_top_of_uniformizers (hH : IsOpen (H : Set (Idele K))) (hd : diag.range ≤ H)
    (hs : ∀ᶠ w : FinPlace K in cofinite,
      ∃ y, w.ord y = 1 ∧ single (.fin w) y ∈ H) : H = ⊤ := by
  apply eq_top (H.isClosed_of_isOpen hH) hd
  rw [Place.eventually_iff_fin]
  filter_upwards [hs, Place.eventually_iff_fin.mp (eventually_single_le hH)]
    with w ⟨y, ho, hy⟩ huge
  exact single_range_le_of_ord huge ho hy

/-! ### S-ideles -/

/-- Units away from S (at finite places). -/
def level (S : Set (Place K)) : Subgroup (Idele K) :=
  box fun w => if w ∈ S then ⊤ else w.subgroup

lemma mem_level : x ∈ level S ↔ ∀ v ∉ S, x v ∈ v.subgroup := by
  rw [level, mem_box]
  exact forall_congr' fun v => by split <;> simp [*]

lemma level_mono : Monotone (level (K := K)) :=
  fun _ _ h _ hx => mem_level.mpr fun v hv => (mem_level.mp hx) _ (mt (@h v) hv)

lemma isOpen_level (S : Set (Place K)) : IsOpen (level S : Set (Idele K)) := by
  apply isOpen_box
  · intro w
    split
    · exact isOpen_univ
    · exact w.isOpen_subgroup
  · exact .of_forall fun w => by split <;> simp

lemma single_mem_level (y : v.Completionˣ) :
    single v y ∈ level S ↔ (v ∉ S → y ∈ v.subgroup) := by
  rw [level, single_mem_box]
  split <;> simp [*]

lemma packs_mem_level (hS : S.Finite) (y : (v : S) → v.val.Completionˣ) :
    packs S hS y ∈ level S :=
  mem_level.mpr fun w hw => by rw [packs_of_notMem _ _ hw]; simp

def tail (S : Set (Place K)) : Subgroup (Idele K) :=
  level S ⊓ (block S).ker

lemma mem_tail : x ∈ tail S ↔ x ∈ level S ∧ block S x = 1 := Iff.rfl

lemma mem_tail_iff : x ∈ tail S ↔ (∀ w, x w ∈ w.subgroup) ∧ ∀ w ∈ S, x w = 1 := by
  rw [mem_tail, mem_level, funext_iff]
  simp only [Subtype.forall, block_apply, Pi.one_apply]
  refine ⟨fun ⟨h, hh⟩ => ⟨fun w => ?_, hh⟩,
    fun ⟨h, hh⟩ => ⟨fun w _ => h w, hh⟩⟩
  by_cases hw : w ∈ S
  · rw [hh w hw]; simp
  exact h w hw

lemma tail_eq_box (S : Set (Place K)) :
    tail S = box (fun w => if w ∈ S then ⊥ else w.subgroup) := by
  apply Subgroup.ext
  intro x
  rw [mem_tail_iff, mem_box, ← forall_and]
  exact forall_congr' fun w => by
    by_cases hw : w ∈ S
    · simp [hw]
      intro h; simp [h]
    simp [hw]

lemma tail_anti : Antitone (tail (K := K)) := by
  intro s t h x hx
  rw [mem_tail_iff] at hx ⊢
  exact ⟨hx.1, fun w hw => hx.2 w (h hw)⟩

lemma tail_le_level (S T : Set (Place K)) : tail S ≤ level T :=
  fun _ hx => mem_level.mpr fun w _ => (mem_tail_iff.mp hx).1 w

lemma div_packs_block_mem_tail (hS : S.Finite) (hx : x ∈ level S) :
    x / packs S hS (block S x) ∈ tail S :=
  mem_tail.mpr ⟨(level S).div_mem hx (packs_mem_level _ _), by simp⟩

lemma isCompact_tail (hs : ∀ v : Place K, v.IsInf → v ∈ S) :
    IsCompact (tail S : Set (Idele K)) := by
  rw [tail_eq_box]
  apply isCompact_pi
  · intro w
    dsimp only
    split
    · exact isCompact_singleton
    · exact w.isCompact_subgroup (mt (hs w) ‹_›)
  · refine .of_forall fun w => ?_
    exact show (if w ∈ S then ⊥ else w.subgroup) ≤ w.subgroup from by split <;> simp

lemma tail_le_iff (hH : IsClosed (H : Set (Idele K))) :
    tail S ≤ H ↔ ∀ w ∉ S, w.subgroup ≤ H.comap (single w) := by
  rw [tail_eq_box]
  constructor
  · intro h w hw y hy
    apply h
    rw [single_mem_box, ite_eq_right hw]; exact hy
  · intro h
    exact box_le hH (fun w => by split; exact bot_le; exact h w ‹_›)

lemma exists_places (hS : S.Finite) :
    ∃ s : Set Nat.Primes, s.Finite ∧ S ⊆ places K s :=
  ⟨_, (hS.image Place.base).preimage (Option.some_injective _).injOn, by
    rintro (_|v) hv
    · exact inf_mem_places _
    exact ⟨_, hv, rfl⟩⟩

lemma exists_tail_le (hH : IsOpen (H : Set (Idele K))) :
    ∃ s : Set Nat.Primes, s.Finite ∧ tail (places K s) ≤ H := by
  have h : {w | ¬w.subgroup ≤ H.comap (single w)}.Finite := eventually_single_le hH
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, (tail_le_iff (H.isClosed_of_isOpen hH)).mpr fun _ hw => of_not_not (fun hx => hw (h hx))⟩

variable (K) in
abbrev restricted (s : Set Nat.Primes) : Subgroup (Idele K) :=
  level (places K s)

lemma restricted_mono : Monotone (restricted K) :=
  level_mono.comp places_mono

lemma exists_restricted (x : Idele K) :
    ∃ s : Set Nat.Primes, s.Finite ∧ x ∈ restricted K s := by
  have h : {w | x w ∉ w.subgroup}.Finite := x.2
  obtain ⟨s, hs, h⟩ := exists_places h
  exact ⟨s, hs, mem_level.mpr fun w hw => of_not_not (fun hx => hw (h hx))⟩

@[simp] lemma diag_mem_restricted (s : Set Nat.Primes) (a : Kˣ) :
    diag a ∈ restricted K s ↔ a ∈ SUnits K s := by
  rw [mem_level, mem_SUnits]
  constructor
  · exact fun h v hv => by simpa using h (.fin v) hv
  · rintro h (_ | v) hv
    · exact (hv (inf_mem_places _)).elim
    · simpa using h v hv

variable (K) in
def Clears (s : Set Nat.Primes) : Prop :=
  restricted K s ⊔ diag.range = ⊤

lemma Clears.mono {s t : Set Nat.Primes} (h : Clears K s) (hle : s ⊆ t) :
    Clears K t := by
  unfold Clears at *
  apply top_unique
  exact h.ge.trans (sup_le_sup (restricted_mono hle) le_rfl)

def clearsPow (S : Set (Place K)) (m : ℕ) : Prop :=
  ∀ x : Idele K, x ^ m ∈ level S ⊔ diag.range

lemma Clears.clearsPow {s : Set Nat.Primes} (h : Clears K s) :
    Idele.clearsPow (places K s) 1 := fun _ => h.symm ▸ Subgroup.mem_top _

section Extend

variable {m : ℕ} (h : clearsPow S m) {G : Type*} [CommGroup G] (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1)

def represents (S : Set (Place K)) (m : ℕ) (x : Idele K) (y : level S) : Prop :=
  x ^ m / (y : Idele K) ∈ diag.range

lemma clearsPow.represents (h : clearsPow S m) (x : Idele K) :
    ∃ y, represents S m x y := by
  obtain ⟨y, hy, z, hz, e⟩ := Subgroup.mem_sup.mp (h x)
  refine ⟨⟨y, hy⟩, ?_⟩
  change x ^ m / y ∈ diag.range
  rwa [← e, mul_div_cancel_left]

def extendFun (h : clearsPow S m) (f : level S →* G) (x : Idele K) : G :=
  f (h.represents x).choose

include hf

lemma extendFun_eq {x : Idele K} {y : level S} (hy : represents S m x y) :
    extendFun h f x = f y := by
  let z := (h.represents x).choose
  change f z = f y
  have hz : represents S m x z := (h.represents x).choose_spec
  have hh : (z : Idele K) / y ∈ diag.range := by
    have he := diag.range.div_mem hy hz
    rwa [div_div_div_cancel_left] at he
  obtain ⟨a, ha⟩ := hh
  have ha' : diag a ∈ level S := ha ▸ (level S).div_mem z.2 y.2
  rw [← div_eq_one, ← map_div, show z / y = ⟨diag a, ha'⟩ from Subtype.ext ha.symm, hf]

/-- Extension of an m-th power to all ideles, trivial on principal ideles. -/
def extend (h : clearsPow S m) (f : level S →* G)
    (hf : ∀ a (ha : diag a ∈ level S), f ⟨diag a, ha⟩ = 1) :
    Idele K →* G where
  toFun := extendFun h f
  map_one' := by
    have : represents S m 1 1 := by simp [represents]
    rw [extendFun_eq h f hf this, map_one]
  map_mul' x y := by
    obtain ⟨u, hu⟩ := h.represents x
    obtain ⟨v, hv⟩ := h.represents y
    rw [extendFun_eq h f hf hu, extendFun_eq h f hf hv, ← map_mul]
    apply extendFun_eq h f hf
    rw [represents, mul_pow, Subgroup.coe_mul, mul_div_mul_comm]
    exact diag.range.mul_mem hu hv

@[simp] lemma extend_apply (y : level S) : extend h f hf y = f y ^ m := by
  rw [← map_pow]
  exact extendFun_eq h f hf (by simp [represents])

@[simp] lemma extend_diag (a : Kˣ) : extend h f hf (diag a) = 1 := by
  rw [← map_one f]
  exact extendFun_eq h f hf (by
    simp only [represents, Subgroup.coe_one, div_one, ← map_pow]
    exact ⟨_, rfl⟩)

lemma continuous_extend [TopologicalSpace G] [IsTopologicalGroup G] (hc : Continuous f) :
    Continuous (extend h f hf) := by
  apply continuous_of_continuousAt_one
  refine ContinuousWithinAt.continuousAt ?_ ((isOpen_level S).mem_nhds (level S).one_mem)
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (level S).one_mem]
  exact ((hc.pow m).congr (fun y => (extend_apply h f hf y).symm)).continuousAt

lemma isOpen_ker_extend (hc : IsOpen (f.ker : Set (level S))) :
    IsOpen ((extend h f hf).ker : Set (Idele K)) := by
  have ho := ((isOpen_level S).isOpenMap_subtype_val _ hc)
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine mem_of_superset (ho.mem_nhds ⟨1, f.ker.one_mem, rfl⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  change extend h f hf x = 1
  rw [extend_apply, show f x = 1 from hx, one_pow]

end Extend

/-! ### Ray quotients -/

variable {s : Set Nat.Primes}

lemma Clears.factor (h : Clears K s) (x : Idele K) :
    ∃ y ∈ restricted K s, ∃ a, x = y * diag a := by
  obtain ⟨y, hy, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp
    (show x ∈ restricted K s ⊔ diag.range from h.symm ▸ Subgroup.mem_top _)
  exact ⟨y, hy, a, e.symm⟩

lemma Clears.packs_surjective (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    Function.Surjective
      ((QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H q
  obtain ⟨y, hy, a, rfl⟩ := h.factor x
  use block (places K s) y
  rw [MonoidHom.comp_apply]
  symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  rw [mul_comm y, mul_div_assoc]
  exact H.mul_mem (hd ⟨a, rfl⟩) (ht (div_packs_block_mem_tail _ hy))

lemma Clears.index_comap_packs (h : Clears K s) (hs : s.Finite)
    (ht : tail (places K s) ≤ H) (hd : diag.range ≤ H) :
    (H.comap (packs (places K s) (places_finite hs))).index = H.index := by
  let f := (QuotientGroup.mk' H).comp (packs (places K s) (places_finite hs))
  have : f.ker = H.comap (packs (places K s) (places_finite hs)) :=
    Subgroup.ext fun _ => QuotientGroup.eq_one_iff _
  rw [← this, Subgroup.index_ker, f.range_eq_top.mpr (h.packs_surjective hs ht hd)]
  simp [Subgroup.index]

lemma packs_block_mem (hS : S.Finite) (ht : tail S ≤ H) (hx : x ∈ level S) :
    packs S hS (block S x) ∈ H ↔ x ∈ H := by
  rw [← H.mul_mem_cancel_left (ht (div_packs_block_mem_tail hS hx)),
    div_mul_cancel]

lemma comap_packs_ray (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).comap (packs (places K s) (places_finite hs)) =
      H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag) := by
  let T := places K s
  have ht := places_finite (K := K) hs
  apply le_antisymm
  · intro y hy
    change packs T ht y ∈ H ⊔ diag.range at hy
    obtain ⟨x, hx, _, ⟨a, rfl⟩, e⟩ := Subgroup.mem_sup.mp hy
    have ha : a ∈ SUnits K s :=
      (diag_mem_restricted ..).mp (((restricted K s).mul_mem_cancel_left (h₂ hx)).mp
        (e.symm ▸ packs_mem_level ht y))
    refine Subgroup.mem_sup.mpr ⟨block T x, (packs_block_mem ht h₁ (h₂ hx)).mpr hx,
      block T (diag a), ⟨a, ha, rfl⟩, ?_⟩
    rw [← map_mul, e, block_packs]
  · refine sup_le (Subgroup.comap_mono le_sup_left) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (packs_block_mem ht (h₁.trans le_sup_left)
      ((diag_mem_restricted ..).mpr ha)).mpr (Subgroup.mem_sup_right ⟨a, rfl⟩)

lemma Clears.ray_index (h : Clears K s) (hs : s.Finite)
    (h₁ : tail (places K s) ≤ H) (h₂ : H ≤ restricted K s) :
    (H ⊔ diag.range).index =
      (H.comap (packs (places K s) (places_finite hs)) ⊔
        (SUnits K s).map ((block (places K s)).comp diag)).index := by
  rw [← comap_packs_ray hs h₁ h₂]
  exact (h.index_comap_packs hs (h₁.trans le_sup_left) le_sup_right).symm

end Idele
end OAI.NumberTheory.Transcendence.Arith
