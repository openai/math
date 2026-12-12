module

public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Relative Galois groups

Group-centric wrappers for extensions of algebraic subfields of the
complex numbers. For `K ≤ L` and `(GKrel K L).Normal`, use
`GK K ⧸ GKrel K L` to reason about the relative group; to access
the natural action on the bigger field turn on `letI := incAlg h`
and use `galRelEquiv`.
-/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Transcendence

open IntermediateField Topology

variable {K L M : IntermediateField ℚ ℂ}

/-- Ring-hom inclusion. -/
abbrev inc (h : K ≤ L) : K →+* L := (inclusion h).toRingHom

/-- Algebra structure of an inclusion. -/
abbrev incAlg (h : K ≤ L) : Algebra K L := (inc h).toAlgebra

lemma inc_comp_inc (h : K ≤ L) (h' : L ≤ M) :
    (inc h').comp (inc h) = inc (h.trans h') := rfl

lemma tower_inc (h : K ≤ L) (h' : L ≤ M) :
    letI := incAlg h; letI := incAlg h'; letI := incAlg (h.trans h')
    IsScalarTower K L M := by
  let := incAlg h; let := incAlg h'; let := incAlg (h.trans h')
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Absolute Galois group of the overfield as subgroup of the base
group (when `K ≤ L`). -/
abbrev GKrel (K L : IntermediateField ℚ ℂ) : Subgroup (GK K) :=
  (GK L).subgroupOf (GK K)

lemma mem_GKrel {g : GK K} : g ∈ GKrel K L ↔ (g : GQ) ∈ GK L := Iff.rfl

lemma isClosed_GKrel : IsClosed (GKrel K L : Set (GK K)) :=
  (isClosed_GK L).preimage continuous_subtype_val

lemma isOpen_GKrel [NumberField L] : IsOpen (GKrel K L : Set (GK K)) :=
  (isOpen_GK L).preimage continuous_subtype_val

lemma map_subtype_GKrel (h : K ≤ L) : (GKrel K L).map (GK K).subtype = GK L :=
  (Subgroup.subgroupOf_map_subtype _ _).trans (inf_eq_left.mpr (GK_antitone h))

lemma GKrel_sup [NumberField L] [NumberField M] :
    GKrel K (L ⊔ M) = GKrel K L ⊓ GKrel K M := by rw [GKrel, GK_sup]; rfl

@[simp] lemma GKrel_self : GKrel K K = ⊤ := by ext; simp

/-- Relative form of `exists_GK_eq`. -/
lemma exists_GKrel_eq [NumberField K] (U : Subgroup (GK K)) (hU : IsOpen (U : Set (GK K))) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ GKrel K L = U := by
  obtain ⟨L, hL, h⟩ := exists_GK_eq (U.map (GK K).subtype)
    ((isOpen_GK K).isOpenMap_subtype_val _ hU)
  refine ⟨L, hL, (GK_le_iff _ _).mp ?_, ?_⟩
  · rw [h]; rintro _ ⟨g, -, rfl⟩; exact g.prop
  · rw [GKrel, h]
    exact Subgroup.comap_map_eq_self_of_injective (GK K).subtype_injective _

section Algebraic

variable [Algebra.IsAlgebraic ℚ K] [Algebra.IsAlgebraic ℚ L]

lemma alg_le_qbar : K ≤ qbar := le_algebraicClosure ℚ ℂ K

/-- Inclusions of algebraic fields into our fixed closure. -/
abbrev inclAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : K →+* qbar :=
  inc alg_le_qbar

@[simp] lemma coe_inclAlg (x : K) : (inclAlg K x : ℂ) = x := rfl

lemma mem_GK_iff_alg {g : GQ} : g ∈ GK K ↔ ∀ x, g (inclAlg K x) = inclAlg K x := by
  rw [mem_GK]
  exact ⟨fun h x => h _ x.prop, fun h x hx => h ⟨x,hx⟩⟩

@[simp] lemma GK_apply_inclAlg (g : GK K) (x : K) :
    (g : GQ) (inclAlg K x) = inclAlg K x := mem_GK_iff_alg.mp g.prop x

omit [Algebra.IsAlgebraic ℚ K] in
lemma GK_le_iff_alg : GK K ≤ GK L ↔ L ≤ K :=
  ⟨fun h x hx =>
    (forall_GK_apply_eq_iff K (x := inclAlg L ⟨x,hx⟩)).mp
      fun _ hg => mem_GK_iff_alg.mp (h hg) _, fun h => GK_antitone h⟩

/-- Algebra structure on `qbar`. -/
abbrev qbAlg (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] : Algebra K qbar :=
  incAlg alg_le_qbar

attribute [local instance] qbAlg

local instance qbAlg_alg : Algebra.IsAlgebraic K qbar :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) _

local instance qbAlg_galois : IsGalois K qbar :=
  IsGalois.tower_top_of_isGalois ℚ _ _

lemma tower_qb (h : K ≤ L) :
    letI := incAlg h
    IsScalarTower K L qbar := tower_inc h alg_le_qbar

/-- Switch base algebra on the Galois group. -/
def GKEquiv (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K] :
    GK K ≃* Gal(qbar/K) where
  toFun g :=
    { (g : GQ) with
      commutes' := GK_apply_inclAlg g }
  invFun g := ⟨g.restrictScalars ℚ, mem_GK_iff_alg.mpr g.commutes⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma GKEquiv_apply (g : GK K) (x : qbar) :
    GKEquiv K g x = (g : GQ) x := rfl

lemma normal_GKrel_iff (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).Normal ↔ IsGalois K L := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let f := IsScalarTower.toAlgHom K L qbar
  let e : L ≃ₐ[K] f.fieldRange := AlgEquiv.ofInjectiveField f
  have heq : GKrel K L = f.fieldRange.fixingSubgroup.comap (GKEquiv K).toMonoidHom := by
    ext g
    rw [Subgroup.mem_comap, mem_GKrel, mem_GK_iff_alg, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ ⟨x,rfl⟩⟩
  rw [heq, Subgroup.normal_comap_iff_of_surjective (GKEquiv K).surjective,
    InfiniteGalois.normal_iff_isGalois]
  exact e.transfer_galois.symm

variable (h : K ≤ L) [(GKrel K L).Normal]

lemma galoisRel : letI := incAlg h; IsGalois K L :=
  (normal_GKrel_iff h).mp inferInstance

/-- Restriction to the extension. -/
def restrictRel :
    letI := incAlg h
    GK K →* Gal(L/K) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  (AlgEquiv.restrictNormalHom L).comp (GKEquiv K).toMonoidHom

lemma restrictRel_surjective : Function.Surjective (restrictRel h) := by
  let := incAlg h
  let : IsScalarTower K L qbar := tower_qb h
  let : IsGalois K L := galoisRel h
  exact (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) qbar).comp (GKEquiv K).surjective

@[simp] lemma inclAlg_restrictRel (g : GK K) (x : L) :
    inclAlg L (restrictRel h g x) = (g : GQ) (inclAlg L x) :=
  letI := incAlg h
  letI : IsScalarTower K L qbar := tower_qb h
  letI : IsGalois K L := galoisRel h
  AlgEquiv.restrictNormal_commutes (GKEquiv K g) L x

@[simp] lemma coe_restrictRel (g : GK K) (x : L) :
    (restrictRel h g x : ℂ) = ((g : GQ) (inclAlg L x) : ℂ) :=
  congrArg Subtype.val (inclAlg_restrictRel h g x)

@[simp] lemma ker_restrictRel : (restrictRel h).ker = GKrel K L := by
  let := incAlg h
  ext g
  rw [mem_GKrel, mem_GK_iff_alg, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  simp_rw [← inclAlg_restrictRel h, (inclAlg L).injective.eq_iff]
  rfl

@[fun_prop] lemma continuous_restrictRel : Continuous (restrictRel h) := by
  let := incAlg h
  rw [continuous_krull_iff]
  intro x hx g
  have hx' : IsAlgebraic ℚ (inclAlg L x) := Algebra.IsAlgebraic.isAlgebraic _
  filter_upwards [(continuous_subtype_val.tendsto g).eventually
      (eventually_krull_apply_eq hx' (g : GQ))] with i hi
  apply (inclAlg L).injective
  rwa [inclAlg_restrictRel, inclAlg_restrictRel]

set_option synthInstance.maxHeartbeats 200000 in
/-- Identification of the quotient with the Galois group. -/
def galRelEquiv :
    letI := incAlg h
    GK K ⧸ GKrel K L ≃ₜ* Gal(L/K) := by
  letI := incAlg h
  have : IsGalois K L := galoisRel h
  let f := QuotientGroup.lift (GKrel K L) (restrictRel h) (ker_restrictRel h).ge
  have hb : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro x hx
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ x
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [← ker_restrictRel h]
      exact hx
    · intro g
      obtain ⟨x,rfl⟩ := restrictRel_surjective h g
      exact ⟨x,rfl⟩
  let e := MulEquiv.ofBijective f hb
  have he : Continuous e.toEquiv :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_restrictRel h)
  letI : Algebra.IsIntegral K L := ⟨IsGalois.integral K⟩
  letI : T2Space Gal(L/K) := krullTopology_t2
  exact ⟨e, he, he.homeoOfEquivCompactToT2.symm.continuous⟩

@[simp] lemma galRelEquiv_mk (g : GK K) : galRelEquiv h g = restrictRel h g := rfl

end Algebraic

lemma GKrel_antitone : Antitone (GKrel K) :=
  fun _ _ h => Subgroup.subgroupOf_mono _ (GK_antitone h)

lemma GKrel_le_iff [Algebra.IsAlgebraic ℚ M] (h : K ≤ L) :
    GKrel K L ≤ GKrel K M ↔ M ≤ L :=
  ⟨fun h' => GK_le_iff_alg.mp fun g hg =>
    @h' (⟨g, GK_antitone h hg⟩ : GK K) hg,
    fun h => GKrel_antitone h⟩

lemma index_GKrel [NumberField K] [NumberField L] (h : K ≤ L) :
    letI := incAlg h
    (GKrel K L).index = Module.finrank K L := by
  let := incAlg h
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := GK K))
  rw [GKrel, ← Subgroup.relIndex, Subgroup.relIndex_mul_index (GK_antitone h),
    index_GK, index_GK, mul_comm, Module.finrank_mul_finrank ℚ]

end OAI.NumberTheory.Transcendence
