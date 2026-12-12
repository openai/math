module

public import Mathlib.Topology.Algebra.Ring.Compact
public import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Filtration

/-!
# Bundled compact Noetherian local algebras

Auxiliary for Paper 6's elliptic-curve L-values application.
We work with compact Hausdorff Noetherian local rings. By
`Topology.Algebra.Ring.Compact` they have finite residue fields; by
Krull intersection their topology is adic. In particular they are
complete Noetherian local (CNL) rings.

A `CNL O` here is such a ring equipped with an algebra structure over
`O`; in practice `O` will itself be such a ring, often a DVR. We
measure maps simply by `→ₐ[O]`, since maps between such rings are
automatically local and continuous. We call the algebra strict if
there is no residue extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Filter Function Topology IsLocalRing

/-- A compact Hausdorff Noetherian local `O`-algebra. -/
structure CNL (O : Type) [CommRing O] where
  carrier : Type
  [commRing : CommRing carrier]
  [algebra : Algebra O carrier]
  [isLocalRing : IsLocalRing carrier]
  [isNoetherianRing : IsNoetherianRing carrier]
  [topology : TopologicalSpace carrier]
  [isTopologicalRing : IsTopologicalRing carrier]
  [compact : CompactSpace carrier]
  [t2 : T2Space carrier]

namespace CNL

attribute [instance] commRing algebra isLocalRing isNoetherianRing
  topology isTopologicalRing compact t2

variable {O : Type} [CommRing O]
instance : CoeSort (CNL O) Type := ⟨carrier⟩

variable (O) in
/-- Bundle a compact Hausdorff Noetherian local `O`-algebra. -/
abbrev of (A : Type) [CommRing A] [Algebra O A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A] : CNL O :=
  ⟨A⟩

variable (O) in
/-- The base as algebra over itself. -/
abbrev base [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] : CNL O := of O O

/-! ### Recovering the adic topology -/

lemma directed_le_of_iInter_subset {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty ι] {K : ι → Set X} (hd : Directed (· ⊇ ·) K) (hc : ∀ i, IsClosed (K i))
    {U : Set X} (hu : IsOpen U) (h : (⋂ i, K i) ⊆ U) : ∃ i, K i ⊆ U := by
  suffices ∃ i, Uᶜ ⊆ (K i)ᶜ by simpa only [Set.compl_subset_compl] using this
  apply hu.isClosed_compl.isCompact.elim_directed_cover _ (fun i ↦ (hc i).isOpen_compl)
  · rwa [← Set.compl_iInter, Set.compl_subset_compl]
  · intro i j
    obtain ⟨k, hi, hj⟩ := hd i j
    exact ⟨k, Set.compl_subset_compl.2 hi, Set.compl_subset_compl.2 hj⟩

section
variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

theorem isAdic : IsAdic (maximalIdeal R) := by
  refine isAdic_iff.2 ⟨isOpen_maximalIdeal_pow R, ?_⟩
  intro U hu
  obtain ⟨V, hvu, hv, hv0⟩ := mem_nhds_iff.1 hu
  obtain ⟨n, hn⟩ := directed_le_of_iInter_subset (K := fun n : ℕ ↦ (↑(maximalIdeal R ^ n) : Set R))
    (Antitone.directed_ge fun _ _ hij ↦ Ideal.pow_le_pow_right hij)
    (fun _ ↦ inferInstance) hv (by
      rw [← Submodule.coe_iInf, Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top']
      simpa)
  exact ⟨n, hn.trans hvu⟩

theorem isAdicComplete : IsAdicComplete (maximalIdeal R) R := by
  let := IsTopologicalAddGroup.rightUniformSpace R
  let : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  exact (isAdic R).isAdicComplete_iff.2 ⟨inferInstance, inferInstance⟩

theorem isLinearTopology : IsLinearTopology R R :=
  IsLinearTopology.mk_of_hasBasis _ (isAdic R).hasBasis_nhds_zero

theorem finiteQuotient (n : ℕ) : Finite (R ⧸ maximalIdeal R ^ n) :=
  isOpen_iff_finite_quotient.mp (isOpen_maximalIdeal_pow R n)

variable {R}

lemma isTopologicallyNilpotent_iff {x : R} :
    IsTopologicallyNilpotent x ↔ x ∈ maximalIdeal R := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (h.eventually (isOpen_maximalIdeal R |>.mem_nhds (Ideal.zero_mem _))).exists
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance _ hn
  · intro h
    rw [IsTopologicallyNilpotent, (isAdic R).hasBasis_nhds_zero.tendsto_right_iff]
    intro n _
    filter_upwards [eventually_ge_atTop n] with m hm
    exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow h m)

end

instance (R : CNL O) : IsAdicComplete (maximalIdeal R) R := isAdicComplete R
instance (R : CNL O) : IsLinearTopology R R := isLinearTopology R
instance (R : CNL O) (n : ℕ) : Finite (R ⧸ maximalIdeal R ^ n) := finiteQuotient R n

/-! ### Maps -/

section
variable {R S F : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F)

lemma isLocalHom_of_torsion (h : ∀ x : (ResidueField S)ˣ, IsOfFinOrder x) : IsLocalHom f := by
  constructor
  intro x hx
  obtain ⟨n, hn, hf⟩ := (h (hx.map (residue S)).unit).exists_pow_eq_one
  have he : residue S (f x) ^ n = 1 := congrArg Units.val hf
  rcases isUnit_or_isUnit_one_sub_self (x ^ n) with hx | hx
  · exact (isUnit_pow_iff hn.ne').1 hx
  · have hne := ((hx.map f).map (residue S)).ne_zero
    simp [he] at hne

lemma isLocalHom [Finite (ResidueField S)] : IsLocalHom f :=
  isLocalHom_of_torsion f isOfFinOrder_of_finite

protected lemma map_mem [Finite (ResidueField S)] {x} (h : x ∈ maximalIdeal R) :
    f x ∈ maximalIdeal S :=
  fun hu ↦ h ((isLocalHom f).map_nonunit x hu)

lemma map_mem_pow [Finite (ResidueField S)] {x} {n : ℕ} (h : x ∈ maximalIdeal R ^ n) :
    f x ∈ maximalIdeal S ^ n := by
  have h' := Ideal.mem_map_of_mem f h
  rw [Ideal.map_pow] at h'
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun _ ↦ CNL.map_mem f) n h'

variable [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  [IsNoetherianRing S] [TopologicalSpace S] [IsTopologicalRing S] [CompactSpace S] [T2Space S]

protected theorem continuous : Continuous f :=
  continuous_of_tendsto_nhds_zero f <|
    ((isAdic R).hasBasis_nhds_zero.tendsto_iff (isAdic S).hasBasis_nhds_zero).2
      fun n _ ↦ ⟨n, trivial, fun _ ↦ map_mem_pow f⟩

variable (R S) in
lemma continuousSMul [Algebra R S] : ContinuousSMul R S := by
  constructor
  simp_rw [Algebra.smul_def]
  exact ((CNL.continuous (algebraMap R S)).comp continuous_fst).mul continuous_snd

end

instance (S : CNL O) [IsLocalRing O] : IsLocalHom (algebraMap O S) := isLocalHom _

instance (S : CNL O) [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] :
    ContinuousSMul O S := continuousSMul O S

/-! ### Strictness -/

/-- The residue comes entirely from `O`. -/
def Strict (R : CNL O) : Prop :=
  ∀ x : R, ∃ c : O, x - algebraMap O R c ∈ maximalIdeal R

variable (O) in
theorem strict_base [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] :
    (base O).Strict := fun x ↦ ⟨x, by change x - x ∈ _; simp⟩

variable {R S : CNL O}

theorem Strict.of_map (h : S.Strict) (f : R →ₐ[O] S) : R.Strict := by
  intro x
  obtain ⟨c, hc⟩ := h (f x)
  rw [← f.commutes, ← map_sub] at hc
  exact ⟨c, fun hu ↦ hc (hu.map f)⟩

theorem Strict.of_surjective (h : R.Strict) (f : R →ₐ[O] S) (hf : Surjective f) : S.Strict := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  obtain ⟨c, hc⟩ := h x
  exact ⟨c, by simpa using CNL.map_mem f hc⟩

section
variable [IsLocalRing O]

lemma strict_iff : R.Strict ↔ Bijective (algebraMap (ResidueField O) (ResidueField R)) := by
  simp only [Bijective, (algebraMap (ResidueField O) (ResidueField R)).injective, Surjective,
    residue_surjective.forall, residue_surjective.exists, Strict,
    ← residue_eq_zero_iff, map_sub, sub_eq_zero, ResidueField.algebraMap_residue,
    true_and]
  simp only [eq_comm]

/-- Identify residue fields in the strict case. -/
def Strict.residueEquiv (h : R.Strict) : ResidueField O ≃ₐ[O] ResidueField R :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom _ _ _) (strict_iff.mp h)

lemma Strict.residueEquiv_apply (h : R.Strict) (x) :
    h.residueEquiv x = algebraMap _ _ x := rfl

/-- Augmentation to the base residue field. -/
def Strict.aug (h : R.Strict) : R →ₐ[O] ResidueField O :=
  h.residueEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom _ _ _)

lemma Strict.aug_surjective (h : R.Strict) : Surjective h.aug :=
  h.residueEquiv.symm.surjective.comp residue_surjective

lemma Strict.residue_aug (h : R.Strict) (x) :
    algebraMap (ResidueField O) (ResidueField R) (h.aug x) = residue R x :=
  h.residueEquiv.apply_symm_apply _

lemma Strict.aug_eq_zero (h : R.Strict) (x) : h.aug x = 0 ↔ x ∈ maximalIdeal R := by
  rw [← residue_eq_zero_iff, ← h.residue_aug]
  exact (map_eq_zero _).symm

lemma Strict.aug_unique (h : R.Strict) (f : R →ₐ[O] ResidueField O) (x) : h.aug x = f x := by
  obtain ⟨c, hc⟩ := h x
  have h1 := (h.aug_eq_zero _).mpr hc
  have surj : Surjective f := fun y ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective y
    exact ⟨_, f.commutes a⟩
  have f0 : f (x - algebraMap _ _ c) = 0 :=
    not_not.mp fun hn ↦ hc ((IsLocalHom.of_surjective f.toRingHom surj).map_nonunit _ (isUnit_iff_ne_zero.mpr hn))
  simpa using h1.trans f0.symm

end

/-! ### Quotients -/

lemma isLocalRing_quotient {A : Type*} [CommRing A] [IsLocalRing A] {I : Ideal A}
    (h : I ≠ ⊤) : IsLocalRing (A ⧸ I) :=
  letI := Ideal.Quotient.nontrivial_iff.mpr h
  .of_surjective' _ Ideal.Quotient.mk_surjective

/-- Quotient by a proper ideal.

Abbrev to identify the carrier definitionally; for local-ring instance inference
on it use `have := CNL.isLocalRing_quotient h` at the point of use. -/
abbrev quotient (R : CNL O) (I : Ideal R) (h : I ≠ ⊤) : CNL O :=
  letI := isLocalRing_quotient h
  of O (R ⧸ I)

lemma Strict.quotient (hs : R.Strict) (I : Ideal R) (h : I ≠ ⊤) :
    (R.quotient I h).Strict :=
  hs.of_surjective (Ideal.Quotient.mkₐ O I) (Ideal.Quotient.mkₐ_surjective O I)

/-! ### Dense generators -/

section
variable {A A' : Type*} [CommRing A] [Algebra O A] [TopologicalSpace A]
    [CommRing A'] [Algebra O A'] [TopologicalSpace A']

lemma mem_of_dense {s : Set A} (hs : Dense (Algebra.adjoin O s : Set A))
    (B : Subalgebra O A) (hc : IsClosed (B : Set A)) (hb : s ⊆ B) (x : A) :
    x ∈ B :=
  closure_minimal (Algebra.adjoin_le hb) hc (hs x)

lemma surjective_of_dense [CompactSpace A'] [T2Space A] (f : A' →ₐ[O] A)
    (hc : Continuous f) {s : Set A} (hs : Dense (Algebra.adjoin O s : Set A))
    (hf : s ⊆ f.range) : Surjective f :=
  mem_of_dense hs f.range (isCompact_range hc).isClosed hf

lemma dense_adjoin_image (f : A →ₐ[O] A') (hc : Continuous f) (hf : Surjective f)
    {s : Set A} (hs : Dense (Algebra.adjoin O s : Set A)) :
    Dense (Algebra.adjoin O (f '' s) : Set A') := by
  rw [Algebra.adjoin_image]
  intro x
  obtain ⟨y, rfl⟩ := hf x
  exact mem_closure_image hc.continuousAt (hs y)

end

/-- If a rule on dense generators interpolates after a separating family of
specializations, then it interpolates before specializing. -/
theorem lift_of_specializations {ι J : Type*} {x : ι → R}
    (hx : Dense (Algebra.adjoin O (Set.range x) : Set R)) (y : ι → S)
    {T : J → Type*} [∀ j, CommRing (T j)] [∀ j, TopologicalSpace (T j)]
    [∀ j, T2Space (T j)] [∀ j, Algebra O (T j)]
    (e : ∀ j, S →ₐ[O] T j) (hc : ∀ j, Continuous (e j))
    (hinj : ∀ a b : S, (∀ j, e j a = e j b) → a = b)
    (h : ∀ j, ∃ f : R →ₐ[O] T j, Continuous f ∧ ∀ i, f (x i) = e j (y i)) :
    ∃ f : R →ₐ[O] S, ∀ i, f (x i) = y i := by
  choose f hfc hf using h
  let E := AlgHom.pi e
  let F := AlgHom.pi f
  have hF (i : ι) : F (x i) = E (y i) := funext fun j ↦ hf j i
  have hr : ∀ a, F a ∈ E.range :=
    mem_of_dense hx (E.range.comap F)
      (((isCompact_range (show Continuous E from continuous_pi hc)).isClosed).preimage
        (show Continuous F from continuous_pi hfc))
      (Set.range_subset_iff.mpr fun i ↦ ⟨_, (hF i).symm⟩)
  let g := AlgEquiv.ofInjective E fun a b hab ↦ hinj a b (congrFun hab)
  refine ⟨g.symm.toAlgHom.comp (F.codRestrict _ hr), fun i ↦ g.symm_apply_eq.mpr ?_⟩
  exact Subtype.ext (hF i)

/-! ### Absolute domains -/

open scoped TensorProduct

/-- For `O` a complete DVR here, a strict flat domain remaining a domain after
base change along any finite extension of coefficient DVRs. -/
structure AbsDomain (R : CNL O) : Prop where
  strict : R.Strict
  domain : IsDomain R
  torsionFree : Module.IsTorsionFree O R
  base_change (O' : CNL O) [IsDomain O'] [IsDiscreteValuationRing O']
    [Module.Finite O O'] [Module.IsTorsionFree O O'] :
    IsDomain (O' ⊗[O] R)

variable (O) in
lemma absDomain_base [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O] [IsDomain O] :
    (base O).AbsDomain where
  strict := strict_base O
  domain := inferInstanceAs (IsDomain O)
  torsionFree := inferInstanceAs (Module.IsTorsionFree O O)
  base_change O' _ _ _ _ :=
    (Algebra.TensorProduct.rid O O O').injective.isDomain _

lemma AbsDomain.of_injective [IsDomain O] [IsDiscreteValuationRing O]
    (h : S.AbsDomain) (f : R →ₐ[O] S) (hf : Injective f) : R.AbsDomain := by
  have := h.domain
  have := h.torsionFree
  refine ⟨h.strict.of_map f, hf.isDomain f, hf.moduleIsTorsionFree f (map_smul f), ?_⟩
  intro O' _ _ _ _
  have := h.base_change O'
  exact Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id O O') f)
    (Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf)

end CNL

end OAI.NumberTheory.Transcendence.Modularity
