module

public import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.Units

/-!
# Adeles and ideles

Standard objects for a number field. We use a unified index `Place K` so that
we can use `RestrictedProduct` directly; both finite and infinite places run
through exactly once. Each completion has exactly the standard topology;
we work with our normalized norm, which extends the norm below.
`Adele` is defined directly as the usual restricted product (and differs in
implementation from Mathlib's `NumberField.AdeleRing`, which treats the
infinite places separately).
`Idele` is the restricted product, and equivalent as a topological group to
the units of the adeles, with Mathlib's unit topology.

Diagonals: `algebraMap` and `Idele.diag`. Single-place injections: `single`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Filter Topology NumberField
open scoped RestrictedProduct Classical

variable {K : Type*} [Field K] [NumberField K]

namespace Place

variable (v : Place K)

/-- Valuation ring at finite places; full field at infinity. -/
def subring : Subring v.Completion :=
  match v with
  | .fin w => (Local.integers (fin w).Completion).toSubring
  | .inf _ => ⊤

@[simp] lemma subring_inf (w : InfinitePlace K) : (inf w).subring = ⊤ := rfl

@[simp] lemma mem_subring_fin (w : FinPlace K) (x : (fin w).Completion) :
    x ∈ (fin w).subring ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma mem_subring (x : v.Completion) :
    x ∈ v.subring ↔ (¬v.IsInf → ‖x‖ ≤ 1) := by cases v <;> simp

lemma isOpen_subring : IsOpen (v.subring : Set v.Completion) := by
  cases v with
  | inf => exact isOpen_univ
  | fin => exact Local.isOpen_integers _

instance : Fact (∀ v : Place K, IsOpen (v.subring : Set v.Completion)) :=
  ⟨isOpen_subring⟩

lemma isCompact_subring (hv : ¬v.IsInf) : IsCompact (v.subring : Set v.Completion) := by
  cases v with
  | inf => simp at hv
  | fin w =>
    exact isCompact_iff_compactSpace.mpr
      (inferInstanceAs (CompactSpace (Local.integers (fin w).Completion)))

/-- Local units at finite places; full multiplicative group at infinity. -/
def subgroup : Subgroup v.Completionˣ :=
  v.subring.toSubmonoid.units

lemma mem_subgroup_subring (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (x : v.Completion) ∈ v.subring ∧
      ((x⁻¹ : v.Completionˣ) : v.Completion) ∈ v.subring := Iff.rfl

@[simp] lemma subgroup_inf (w : InfinitePlace K) : (inf w).subgroup = ⊤ := by
  ext; simp [mem_subgroup_subring]

@[simp] lemma mem_subgroup_fin (w : FinPlace K) (x : (fin w).Completionˣ) :
    x ∈ (fin w).subgroup ↔ ‖(x : (fin w).Completion)‖ = 1 := by
  rw [mem_subgroup_subring, mem_subring_fin, mem_subring_fin, Units.val_inv_eq_inv_val,
    norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero), le_antisymm_iff]

lemma mem_subgroup (x : v.Completionˣ) :
    x ∈ v.subgroup ↔ (¬v.IsInf → ‖(x : v.Completion)‖ = 1) := by cases v <;> simp

lemma isOpen_subgroup : IsOpen (v.subgroup : Set v.Completionˣ) :=
  (v.isOpen_subring.preimage Units.continuous_val).inter
    (v.isOpen_subring.preimage (Units.continuous_val.comp continuous_inv))

instance : Fact (∀ v : Place K, IsOpen (v.subgroup : Set v.Completionˣ)) :=
  ⟨isOpen_subgroup⟩

lemma isCompact_subgroup (hv : ¬v.IsInf) : IsCompact (v.subgroup : Set v.Completionˣ) := by
  have he : Units.val '' (v.subgroup : Set v.Completionˣ) = Metric.sphere 0 1 := by
    ext x
    rw [Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (v.mem_subgroup a).mp ha hv
    · intro hx
      have : x ≠ 0 := norm_pos_iff.mp (hx ▸ zero_lt_one)
      exact ⟨Units.mk0 x this, (v.mem_subgroup _).mpr fun _ => hx, rfl⟩
  rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff, he]
  exact isCompact_sphere _ _

end Place

variable (K) in
/-- Ring of adeles (all places). -/
abbrev Adele := Πʳ v : Place K, [v.Completion, v.subring]

variable (K) in
/-- Group of ideles (all places). -/
abbrev Idele := Πʳ v : Place K, [v.Completionˣ, v.subgroup]

namespace Adele

variable (v : Place K)

instance : LocallyCompactSpace (Adele K) :=
  RestrictedProduct.locallyCompactSpace_of_addGroup _
    (Place.eventually_not_isInf.mono fun v hv => v.isCompact_subring hv)

lemma ext {x y : Adele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h

instance : Algebra K (Adele K) :=
  RingHom.toAlgebra
   { toFun := fun x => ⟨fun v => algebraMap _ _ x, by
       filter_upwards [Place.eventually_le_one x] with w hw
       exact (w.mem_subring _).mpr fun _ => by simpa using hw⟩
     map_zero' := ext fun v => map_zero (algebraMap K v.Completion)
     map_one' := ext fun v => map_one (algebraMap K v.Completion)
     map_mul' := fun x y => ext fun v => map_mul (algebraMap K v.Completion) x y
     map_add' := fun x y => ext fun v => map_add (algebraMap K v.Completion) x y }

@[simp] lemma algebraMap_apply (x : K) :
    algebraMap K (Adele K) x v = algebraMap K v.Completion x := rfl

def eval : Adele K →ₐ[K] v.Completion :=
  { RestrictedProduct.evalRingHom _ v with commutes' := algebraMap_apply v }

@[simp] lemma eval_apply (x : Adele K) : eval v x = x v := rfl

@[simp] lemma smul_apply (a : K) (x : Adele K) (w : Place K) :
    (a • x) w = a • x w := map_smul (eval w) a x

lemma continuous_eval : Continuous (eval v) :=
  RestrictedProduct.continuous_eval v

instance : Nontrivial (Adele K) :=
  let w : InfinitePlace K := Classical.ofNonempty
  (eval (.inf w)).toRingHom.domain_nontrivial

/-- Injection of the local field into the adeles, zero at all other places. -/
def single : v.Completion →+ Adele K where
  toFun := RestrictedProduct.single Place.subring v
  map_zero' := RestrictedProduct.single_zero _ _
  map_add' := RestrictedProduct.single_add _ _

@[simp] lemma single_same (x : v.Completion) : single v x v = x :=
  RestrictedProduct.single_eq_same _ _ _

variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completion) :
    single v x w = 0 := RestrictedProduct.single_eq_of_ne _ _ h

lemma single_injective : Function.Injective (single v) :=
  Function.LeftInverse.injective (g := eval v) (single_same v)

lemma sum_apply {ι : Type*} (s : Finset ι) (f : ι → Adele K) (w : Place K) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  map_sum (eval w) f s

lemma mul_single (x : Adele K) (y : v.Completion) :
    x * single v y = single v (x v * y) :=
  (RestrictedProduct.mul_single _ _ _ _).symm

lemma eventually_mem (x : Adele K) : ∀ᶠ v in cofinite, x v ∈ v.subring := x.2

end Adele

namespace Idele

variable (v : Place K)

instance : LocallyCompactSpace (Idele K) :=
  RestrictedProduct.locallyCompactSpace_of_group _
    (Place.eventually_not_isInf.mono fun v hv => v.isCompact_subgroup hv)

lemma ext {x y : Idele K} (h : ∀ v, x v = y v) : x = y :=
  RestrictedProduct.ext _ _ h

def unitsEquiv : Idele K ≃* (Adele K)ˣ :=
  (RestrictedProduct.unitsEquiv Place.Completion (B := Place.subring (K := K))
    (𝓕 := cofinite)).symm

def toAdele : Idele K →* Adele K :=
  (Units.coeHom _).comp unitsEquiv.toMonoidHom

@[simp] lemma unitsEquiv_val (x : Idele K) : (unitsEquiv x : Adele K) = toAdele x := rfl

@[simp] lemma unitsEquiv_symm_apply (x : (Adele K)ˣ) :
    (unitsEquiv.symm x v : v.Completion) = (x : Adele K) v := rfl

@[simp] lemma toAdele_apply (x : Idele K) : toAdele x v = (x v : v.Completion) := rfl

lemma toAdele_injective : Function.Injective (toAdele (K := K)) :=
  Units.val_injective.comp unitsEquiv.injective

def eval : Idele K →* v.Completionˣ :=
  RestrictedProduct.evalMonoidHom _ v

@[simp] lemma eval_apply (x : Idele K) : eval v x = x v := rfl

lemma continuous_eval : Continuous (eval v) := RestrictedProduct.continuous_eval v

/-- Principal ideles. -/
def diag : Kˣ →* Idele K :=
  unitsEquiv.symm.toMonoidHom.comp (Units.map (algebraMap _ _).toMonoidHom)

lemma diag_apply (x : Kˣ) :
    diag x v = Units.map (algebraMap K v.Completion).toMonoidHom x := rfl

@[simp] lemma diag_apply_val (x : Kˣ) :
    (diag x v : v.Completion) = algebraMap K v.Completion (x : K) := rfl

@[simp] lemma toAdele_diag (x : Kˣ) :
    toAdele (diag x) = algebraMap K (Adele K) (x : K) := rfl

lemma diag_injective : Function.Injective (diag (K := K)) :=
  fun _ _ h => Units.ext ((algebraMap K (Adele K)).injective
    (congrArg toAdele h))

/-- Injection of the local multiplicative group into the ideles. -/
def single : v.Completionˣ →* Idele K where
  toFun := RestrictedProduct.mulSingle Place.subgroup v
  map_one' := RestrictedProduct.mulSingle_one _ _
  map_mul' := RestrictedProduct.mulSingle_mul Place.subgroup v

@[simp] lemma single_same (x : v.Completionˣ) : single v x v = x :=
  RestrictedProduct.mulSingle_eq_same (G := fun v : Place K => v.Completionˣ) Place.subgroup v x

variable {v} in
@[simp] lemma single_ne {w : Place K} (h : w ≠ v) (x : v.Completionˣ) :
    single v x w = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne (G :=
  fun v : Place K => v.Completionˣ) Place.subgroup x h

lemma single_injective : Function.Injective (single v) :=
  Function.LeftInverse.injective (g := eval v) (single_same v)

lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Idele K) (w : Place K) :
    (∏ i ∈ s, f i) w = ∏ i ∈ s, f i w :=
  map_prod (eval w) f s

@[simp] lemma pow_apply (x : Idele K) (n : ℕ) (w : Place K) : (x ^ n) w = x w ^ n := rfl
@[simp] lemma zpow_apply (x : Idele K) (n : ℤ) (w : Place K) : (x ^ n) w = x w ^ n := rfl

lemma eventually_mem (x : Idele K) : ∀ᶠ v in cofinite, x v ∈ v.subgroup := x.2

end Idele

/-! ### Topology -/

namespace RProd

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)}

open RestrictedProduct

lemma tendsto_iff (ha : ∀ i, IsOpen (A i))
    {α : Type*} {l : Filter α} {f : α → Πʳ i, [X i, A i]} {x : Πʳ i, [X i, A i]} :
    Tendsto f l (𝓝 x) ↔
      (∀ i, Tendsto (fun a => f a i) l (𝓝 (x i))) ∧
        ∃ S ∈ (cofinite : Filter ι), ∀ᶠ a in l, ∀ i ∈ S, f a i ∈ A i := by
  constructor
  · intro h
    refine ⟨fun i => ((continuous_eval i).tendsto x).comp h, {i | x i ∈ A i}, x.2, ?_⟩
    exact h ((isOpen_forall_imp_mem ha).mem_nhds (fun i h => h))
  · rintro ⟨hc, S, hs, hf⟩
    let T := S ∩ {i | x i ∈ A i}
    have ht : cofinite ≤ 𝓟 T := le_principal_iff.mpr (inter_mem hs x.2)
    let x' : Πʳ i, [X i, A i]_[𝓟 T] := ⟨x, fun _ hi => hi.2⟩
    let g (a : α) : Πʳ i, [X i, A i]_[𝓟 T] :=
      if h : ∀ i ∈ S, f a i ∈ A i then ⟨f a, fun i hi => h i hi.1⟩ else x'
    have he : inclusion X A ht ∘ g =ᶠ[l] f := by
      filter_upwards [hf] with a ha'
      dsimp only [Function.comp_apply, g]
      erw [dite_eq_left ha']
      rfl
    have hg : Tendsto g l (𝓝 x') := by
      rw [isEmbedding_coe_of_principal.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro i
      exact (hc i).congr' (he.mono fun a e => DFunLike.congr_fun e.symm i)
    exact (((continuous_inclusion ht).tendsto x').comp hg).congr' he

lemma secondCountable [Countable ι] [∀ i, SecondCountableTopology (X i)]
    (ha : ∀ i, IsOpen (A i)) : SecondCountableTopology (Πʳ i, [X i, A i]) := by
  have h (s : Finset ι) : cofinite ≤ 𝓟 (s : Set ι)ᶜ := by simp
  let U (s : Finset ι) := Set.range (inclusion X A (h s))
  have (s : Finset ι) : SecondCountableTopology (U s) :=
    letI : SecondCountableTopology (Πʳ i, [X i, A i]_[𝓟 (s : Set ι)ᶜ]) :=
      isEmbedding_coe_of_principal.isInducing.secondCountableTopology
    (isEmbedding_inclusion_principal (h s)).toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun s => (isOpenEmbedding_inclusion_principal ha (h s)).isOpen_range)
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine Set.mem_iUnion.mpr ⟨hx.toFinset, exists_inclusion_eq_of_eventually _ _ _ (fun i hi => ?_)⟩
  exact of_not_not (fun he => hi (hx.mem_toFinset.mpr he))

end RProd

instance (v : Place K) : SecondCountableTopology v.Completionˣ :=
  Units.isOpenEmbedding_val.isEmbedding.isInducing.secondCountableTopology

namespace Adele

instance : SecondCountableTopology (Adele K) :=
  RProd.secondCountable Place.isOpen_subring

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Adele K} {x : Adele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subring :=
  RProd.tendsto_iff Place.isOpen_subring

lemma continuous_of_eventually
    {X : Type*} [TopologicalSpace X] {f : X → Adele K}
    (hc : ∀ v, Continuous (fun x => f x v))
    (he : ∀ᶠ v in cofinite, ∀ x, f x v ∈ v.subring) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr
    ⟨fun v => (hc v).tendsto x, _, he, .of_forall fun y _ hv => hv y⟩

lemma continuous_single (v : Place K) : Continuous (single v) := by
  refine continuous_of_eventually ?_ ?_
  · intro w
    rcases eq_or_ne w v with rfl | h
    · simp only [single_same]; exact continuous_id
    · simp only [single_ne h]; exact continuous_const
  · filter_upwards [eventually_cofinite_ne v] with w hw x
    simp [single_ne hw]

end Adele

namespace Idele

instance : SecondCountableTopology (Idele K) :=
  RProd.secondCountable Place.isOpen_subgroup

lemma tendsto_iff {α : Type*} {l : Filter α} {f : α → Idele K} {x : Idele K} :
    Tendsto f l (𝓝 x) ↔
      (∀ v, Tendsto (fun a => f a v) l (𝓝 (x v))) ∧
        ∃ S ∈ (cofinite : Filter (Place K)), ∀ᶠ a in l, ∀ v ∈ S, f a v ∈ v.subgroup :=
  RProd.tendsto_iff Place.isOpen_subgroup

lemma continuous_of_eventually
    {X : Type*} [TopologicalSpace X] {f : X → Idele K}
    (hc : ∀ v, Continuous (fun x => f x v))
    (he : ∀ᶠ v in cofinite, ∀ x, f x v ∈ v.subgroup) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun x => tendsto_iff.mpr
    ⟨fun v => (hc v).tendsto x, _, he, .of_forall fun y _ hv => hv y⟩

lemma continuous_single (v : Place K) : Continuous (single v) := by
  refine continuous_of_eventually ?_ ?_
  · intro w
    rcases eq_or_ne w v with rfl | h
    · simp only [single_same]; exact continuous_id
    · simp only [single_ne h]; exact continuous_const
  · filter_upwards [eventually_cofinite_ne v] with w hw x
    simp [single_ne hw]

lemma continuous_toAdele : Continuous (toAdele (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨hc, S, hs, he⟩ := tendsto_iff.mp (tendsto_id (x := 𝓝 x))
  exact Adele.tendsto_iff.mpr
    ⟨fun v => (Units.continuous_val.tendsto _).comp (hc v),
      S, hs, he.mono fun y hy v hv => (hy v hv).1⟩

lemma continuous_unitsEquiv : Continuous (unitsEquiv (K := K)) := by
  apply Units.continuous_iff.mpr
  simp only [← map_inv, Function.comp_def, unitsEquiv_val]
  exact ⟨continuous_toAdele, continuous_toAdele.comp continuous_inv⟩

lemma continuous_unitsEquiv_symm : Continuous (unitsEquiv (K := K)).symm := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨-, S, hs, he⟩ := Adele.tendsto_iff.mp (Units.continuous_val.tendsto x)
  obtain ⟨-, T, ht, he'⟩ := Adele.tendsto_iff.mp ((Units.continuous_val.comp continuous_inv).tendsto x)
  apply tendsto_iff.mpr
  refine ⟨fun v => ?_, S ∩ T, inter_mem hs ht, ?_⟩
  · exact (Units.continuous_map (f := (Adele.eval v).toMonoidHom)
      (Adele.continuous_eval v)).tendsto x
  · filter_upwards [he, he'] with y hy hy' v hv
    exact ⟨hy v hv.1, hy' v hv.2⟩

end Idele

end OAI.NumberTheory.Transcendence.Arith
