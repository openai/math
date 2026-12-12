module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointSchema
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.JointBlocks
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
import Mathlib.GroupTheory.Commutator.Finite

/-!
# Products of data and of arithmetic levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint

open Exponential.Siegel Matrix Groups
open scoped Matrix.Norms.Elementwise

variable {I : Type} [Fintype I] [DecidableEq I]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : I → Type} {N : Type}
variable [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [Fintype N] [DecidableEq N]
variable (e : (Σ i, n i) ≃ N)
variable {G : ∀ i, Subgroup (GL (n i) ℂ)}


section Pi

variable {X : I → Type} [∀ i, Group (X i)]
variable {H : ∀ i, Subgroup (X i)}

omit [Fintype I] [DecidableEq I] in
lemma zClosed_pi [∀ i, Preaffine (X i)] (h : ∀ i, ZClosed (H i : Set (X i))) :
    ZClosed (Subgroup.pi Set.univ H : Set (∀ i, X i)) := by
  have he : (Subgroup.pi Set.univ H : Set (∀ i, X i)) =
      ⋂ i, (fun x => x i) ⁻¹' (H i : Set (X i)) := by
    ext x; simp [Subgroup.mem_pi]
  rw [he]
  exact zClosed_iInter fun i => (h i).preimage (regular_apply i)

omit [Fintype I] [DecidableEq I] in
lemma definedOver_pi [∀ i, HasSigma (X i)] {K : Type} [Field K] [Algebra K ℂ]
    (h : ∀ i, DefinedOver K (H i : Set (X i))) :
    DefinedOver K (Subgroup.pi Set.univ H : Set (∀ i, X i)) := by
  intro σ hσ x hx
  exact (Subgroup.mem_pi _).mpr fun i hi =>
    h i σ hσ ((Subgroup.mem_pi _).mp hx i hi)

lemma zConnected_pi [∀ i, Preaffine (X i)]
    [∀ i, RegularMul (X i)] [∀ i, RegularInv (X i)]
    (h : ∀ i, ZConnected (H i : Set (X i))) :
    ZConnected (Subgroup.pi Set.univ H : Set (∀ i, X i)) := by
  rw [zConnected_iff_le_zIdentityComponent, Subgroup.pi_le_iff]
  intro i
  have hr : Regular (MonoidHom.mulSingle X i) := by
    change Regular (fun x : X i => (Pi.mulSingle i x : ∀ j, X j))
    apply regular_pi
    intro j
    rcases eq_or_ne j i with rfl|hji
    · simp only [Pi.mulSingle_eq_same]
      exact regular_id
    · simp only [Pi.mulSingle_eq_of_ne hji]
      exact regular_const
  exact ((h i).image hr).subset_zIdentityComponent
    (Subgroup.pi_le_iff.mp le_rfl i) (Subgroup.one_mem ((H i).map _))

end Pi
/-! ### Product data -/


lemma qRed_block [StructureTheory] (h : ∀ i, QRed (G i)) :
    QRed (blockGroup e G) := by
  have hc := (zClosed_pi fun i => (h i).closed).map (regular_blockGL e)
  change ZClosed (blockGroup e G : Set (GL N ℂ)) at hc
  refine ⟨hc, (definedOver_pi fun i => (h i).rational).map (equivariant_blockGL e _),
    (zConnected_pi fun i => (h i).connected).image (regular_blockGL e), ?_⟩
  rw [hc.theory.reductive_iff, ← le_bot_iff]
  intro b hb
  let x : blockGroup e G := ⟨b, unipotentRadical_le _ hb⟩
  have hi (i) : blockProj e G i x = 1 := by
    have hc' : ZClosed ((blockProj e G i).range : Set (GL (n i) ℂ)) := by
      rw [blockProj_range]; exact (h i).closed
    have hr' : Reductive (blockProj e G i).range := by
      rw [blockProj_range]; exact (h i).reductive
    exact (hc.theory.reductive_range_iff _ (regular_blockProj e G i) hc').mp hr' x hb
  change x.val = 1
  rw [← blockGL_blockProj, show (fun i => blockProj e G i x) = 1 from funext hi, map_one]

lemma commutator_block (G : ∀ i, Subgroup (GL (n i) ℂ)) :
    ⁅blockGroup e G, blockGroup e G⁆ =
      blockGroup e (fun i => ⁅G i,G i⁆) := by
  rw [blockGroup, ← Subgroup.map_commutator, Subgroup.commutator_pi_pi_of_finite,
    blockGroup]

lemma lie_block {A} (h : A ∈ lieOf (blockGroup e G)) :
    ∃ a, (∀ i, a i ∈ lieOf (G i)) ∧ A = block e a := by
  obtain ⟨D, rfl⟩ := mem_lieOf.mp h
  refine ⟨fun i => D.deriv (fun x => (blockProj e G i x).val), ?_, ?_⟩
  · exact fun i => deriv_mem_lieOf (regular_blockProj e G i)
      (blockProj_mem e G i) (map_one _) D
  apply blocks_ext e e
  · intro i x y
    rw [tangentMat_apply, block, blocks_apply_eq,
      D.deriv_matrix_apply (regular_blockProj e G i).units_val]
    refine congrArg D.eval (funext fun t => ?_)
    rw [← blockGL_blockProj e G t, val_blockGL, block, blocks_apply_eq]
  · intro i j x y hij
    rw [tangentMat_apply, block, blocks_apply_ne _ _ _ _ _ hij]
    have he (t : blockGroup e G) : t.val.val (e ⟨i,x⟩) (e ⟨j,y⟩) = 0 := by
      rw [← blockGL_blockProj e G t, val_blockGL, block, blocks_apply_ne _ _ _ _ _ hij]
    simp [he]

variable {x : ∀ i, HMap (n i)}

lemma grades_block (h : ∀ i, Grades (G i) (x i)) :
    Grades (blockGroup e G) (blockH e x) := by
  intro A hA hne p q hwt
  obtain ⟨a,ha,rfl⟩ := lie_block e hA
  have : ∃ i, a i ≠ 0 := by
    by_contra! hno
    exact hne (by rw [funext hno]; exact blocks_zero ..)
  obtain ⟨i,hi⟩ := this
  apply h i (a i) (ha i) hi p q
  intro s
  specialize hwt s
  rw [blockH, ← map_inv, val_blockGL, val_blockGL, mul_blocks,
    mul_blocks, smul_blocks] at hwt
  exact congrFun (blocks_injective _ _ hwt) i

lemma center_block {a : ∀ i, GL (n i) ℂ}
    (ha : ∀ i, a i ∈ subgroupCenter (G i)) :
    blockGL e a ∈ subgroupCenter (blockGroup e G) := by
  simp only [mem_subgroupCenter] at ha ⊢
  refine ⟨(blockGL_mem _ _ _).mpr (fun i => (ha i).1), ?_⟩
  intro b hb
  obtain ⟨b,hb',rfl⟩ := (mem_blockGroup _ _ _).mp hb
  rw [← map_mul, ← map_mul]
  exact congrArg _ (funext fun i => (ha i).2 _ (hb' i))

lemma cartan_block (h : ∀ i, Cartan (G i) (x i)) :
    Cartan (blockGroup e G) (blockH e x) := by
  constructor
  · rw [blockH, ← map_mul]
    exact center_block e (fun i => (h i).1)
  · rw [blockH, commutator_block]
    convert (isCompact_univ_pi fun i => (h i).2).image (continuous_blockGL e) using 1
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hb,ht⟩
      obtain ⟨a,ha,rfl⟩ := (mem_blockGroup _ _ _).mp hb
      rw [twist_blockGL, ← map_inv, ← map_mul, ← map_mul] at ht
      exact ⟨a, fun i => ⟨ha i, congrFun (blockGL_injective e ht) i⟩, rfl⟩
    · rintro ⟨a,ha,rfl⟩
      rw [twist_blockGL, ← map_inv, ← map_mul, ← map_mul]
      exact ⟨(blockGL_mem _ _ _).mpr (fun i => (ha i).1),
        congrArg _ (funext fun i => (ha i).2)⟩

/-- Decompose with the central factor last. -/
lemma derived_center [LieTheory] {H : Subgroup (GL N ℂ)} (q : QRed H) {a} (ha : a ∈ H) :
    ∃ d ∈ ⁅H,H⁆, ∃ z ∈ subgroupCenter H, d * z = a := by
  obtain ⟨z,hz,d,hd,rfl⟩ := q.closed.lieMore.mul_center_commutator q.reductive q.connected ha
  have hz' := zIdentityComponent_le _ hz
  exact ⟨d,hd,z,hz', (mem_subgroupCenter.mp hz').2 _ (Subgroup.commutator_le_self _ hd)⟩

/-- SV3 for products.

For a normal Q-subgroup K containing the tuple Hodge morphism, projection
to each factor contains that factor's derived group. Commutators using
elements supported in the factor then give all individual derived factors.
-/
lemma noTrivial_block [LieTheory] (q : ∀ i, QRed (G i))
    (h : ∀ i, NoTrivial (G i) (x i)) :
    NoTrivial (blockGroup e G) (blockH e x) := by
  intro K hle hc hr hn hx
  let L := K.comap (blockGL e)
  have le : L ≤ Subgroup.pi Set.univ G :=
    fun _ ha => (Subgroup.mem_pi _).mpr fun _ _ =>
      ((blockGL_mem _ _ _).mp (hle ha)) _
  have lc : ZClosed (L : Set (∀ i, GL (n i) ℂ)) :=
    hc.comap (regular_blockGL e)
  have lr : DefinedOver ℚ (L : Set (∀ i, GL (n i) ℂ)) :=
    hr.comap (equivariant_blockGL e ℚ)
  have ln : Subgroup.pi Set.univ G ≤ Subgroup.normalizer (L : Set _) :=
    (Subgroup.map_le_iff_le_comap.mp hn).trans (Subgroup.le_normalizer_comap _)
  rw [commutator_block, blockGroup, Subgroup.map_le_iff_le_comap, Subgroup.pi_le_iff]
  intro i
  let p := Pi.evalMonoidHom (fun i => GL (n i) ℂ) i
  have hsg {a} (ha : a ∈ G i) : Pi.mulSingle i a ∈ Subgroup.pi Set.univ G :=
    (Subgroup.mulSingle_mem_pi _ _).mpr (fun _ => ha)
  have hi : ⁅G i,G i⁆ ≤ L.map p := by
    apply h i
    · rintro _ ⟨a,ha,rfl⟩
      exact (Subgroup.mem_pi _).mp (le ha) _ trivial
    · exact lc.map (regular_apply i)
    · exact lr.map (fun _ _ _ => rfl)
    · intro a ha
      exact Subgroup.le_normalizer_map p ⟨_, ln (hsg ha), Pi.mulSingle_eq_same ..⟩
    · intro s
      exact ⟨fun i => x i s, hx s, rfl⟩
  rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  change Pi.mulSingle i (a * b * a⁻¹ * b⁻¹) ∈ L
  obtain ⟨d,hd,z,hz,rfl⟩ := derived_center (q i) hb
  obtain ⟨b,hb',rfl⟩ := hi hd
  let c : ∀ i, GL (n i) ℂ := Pi.mulSingle i a
  suffices hcomm : Pi.mulSingle i (a * (p b * z) * a⁻¹ * (p b * z)⁻¹) =
      c * b * c⁻¹ * b⁻¹ by
    rw [hcomm]
    exact L.mul_mem ((Subgroup.le_normalizer_iff.mp ln) _ (hsg ha) b hb') (L.inv_mem hb')
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Pi.mulSingle_eq_same, Pi.mul_apply, Pi.inv_apply, c]
    have : z * a⁻¹ = a⁻¹ * z :=
      ((mem_subgroupCenter.mp hz).2 _ ((G i).inv_mem ha)).symm
    rw [_root_.mul_inv_rev, ← mul_assoc a, mul_assoc (a * _), this]
    simp only [mul_assoc, mul_inv_cancel_left]
    rfl
  · simp [c, hji]

lemma datum_block [LieTheory] (h : ∀ i, Datum (G i) (x i)) :
    Datum (blockGroup e G) (blockH e x) where
  qred := qRed_block e (fun i => (h i).qred)
  hodge := hodgeMap_block e G x (fun i => (h i).hodge)
  grades := grades_block e (fun i => (h i).grades)
  cartan := cartan_block e (fun i => (h i).cartan)
  noTrivial := noTrivial_block e (fun i => (h i).qred) (fun i => (h i).noTrivial)
/-! ### Arithmetic levels -/


variable {Γ : ∀ i, Subgroup (G i)}

lemma mem_blockLevel_equiv (a : ∀ i, G i) :
    blockEquiv e G a ∈ blockLevel e G Γ ↔ ∀ i, a i ∈ Γ i := by
  rw [blockLevel, Subgroup.mem_subgroupOf, val_blockEquiv, blockGL_mem]
  simp

lemma subpoints_block (R : Type) [CommRing R] [Algebra R ℂ]
    (hi : Function.Injective (algebraMap R ℂ)) :
    subpoints (blockGroup e G) R = blockLevel e G (fun i => subpoints (G i) R) := by
  ext x
  obtain ⟨a,rfl⟩ := (blockEquiv e G).surjective x
  rw [mem_blockLevel_equiv]
  exact blockGL_mem_range e _ hi _

lemma relIndex_blockLevel {Γ' : ∀ i, Subgroup (G i)} (h : ∀ i, (Γ i).relIndex (Γ' i) ≠ 0) :
    (blockLevel e G Γ).relIndex (blockLevel e G Γ') ≠ 0 := by
  let p (i) := (Pi.evalMonoidHom (fun i => ↥(G i)) i).comp
    (blockEquiv e G).symm.toMonoidHom
  have he (Δ : ∀ i, Subgroup (G i)) : blockLevel e G Δ = ⨅ i, (Δ i).comap (p i) := by
    ext x
    obtain ⟨a,rfl⟩ := (blockEquiv e G).surjective x
    rw [mem_blockLevel_equiv, Subgroup.mem_iInf]
    simp [p]
  rw [he, he]
  exact Subgroup.relIndex_iInf_ne_zero fun i => _root_.mt
    (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ i))
    (Subgroup.relIndex_comap_ne_zero _ (h i))

lemma arithmetic_block (h : ∀ i, Arithmetic (Γ i)) :
    Arithmetic (blockLevel e G Γ) where
  rational := by
    intro x
    obtain ⟨a,rfl⟩ := (blockEquiv e G).surjective x
    rw [subpoints_block _ _ (RingHom.injective _), mem_blockLevel_equiv, mem_blockLevel_equiv]
    exact fun ha i => (h i).rational (ha i)
  commensurable := by
    rw [subpoints_block _ _ (by exact Int.cast_injective)]
    exact ⟨⟨relIndex_blockLevel _ (fun i => (h i).commensurable.1.relIndex_ne_zero)⟩,
      ⟨relIndex_blockLevel _ (fun i => (h i).commensurable.2.relIndex_ne_zero)⟩⟩

lemma conjH_blockEquiv (a : ∀ i, G i) :
    conjH (blockEquiv e G a).val (blockH e x) =
      blockH e (fun i => conjH (a i).val (x i)) :=
  conjH_block ..

lemma actionFree_block (h : ∀ i, ActionFree (G i) (x i) (Γ i)) :
    ActionFree (blockGroup e G) (blockH e x) (blockLevel e G Γ) := by
  intro g hg r hr he s hs
  obtain ⟨a,rfl⟩ := (blockEquiv e G).surjective g
  obtain ⟨t,ht,rfl⟩ := exists_blockH_of_mem_domain _ _ _ hr
  obtain ⟨u,hu,rfl⟩ := exists_blockH_of_mem_domain _ _ _ hs
  rw [mem_blockLevel_equiv] at hg
  rw [conjH_blockEquiv] at he ⊢
  exact congrArg _ (funext fun i =>
    h i _ (hg i) _ (ht i) (congrFun (blockH_injective e he) i) _ (hu i))

/-! ### Tuple projections -/

variable {m : I → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
variable {P : Type} [Fintype P] [DecidableEq P] (d : (Σ i, m i) ≃ P)
variable {H : ∀ i, Subgroup (GL (m i) ℂ)}

variable (p : ∀ i, CentralProj (G i) (H i))

/-- Assemble projections by applying homs on factors of a block product. -/
def toFactorTuple :
    blockGroup e G →* ∀ i, GL (m i) ℂ where
  toFun a i := (p i).hom ((blockEquiv e G).symm a i)
  map_one' := by ext1 i; simp
  map_mul' a b := by ext1 i; simp

lemma regular_toFactorTuple : Regular (toFactorTuple e p) := by
  refine regular_pi fun i => (p i).regular.comp ?_
  exact regular_subtype_iff.mpr (regular_blockProj e G i)

lemma toFactorTuple_equiv (a : ∀ i, G i) :
    toFactorTuple e p (blockEquiv e G a) = fun i => (p i).hom (a i) := by
  change (fun i => (p i).hom ((blockEquiv e G).symm (blockEquiv e G a) i)) = _
  rw [MulEquiv.symm_apply_apply]

lemma rationalOn_toFactorTuple : RationalOn ℚ (toFactorTuple e p) :=
  rationalOn_pi_iff.mpr fun i =>
    (p i).rat.comp (f := fun a => (blockEquiv e G).symm a i) (rationalOn_blockProj e G i ℚ)

lemma range_toFactorTuple :
    (toFactorTuple e p).range = Subgroup.pi Set.univ H := by
  ext b
  rw [MonoidHom.mem_range, Subgroup.mem_pi]
  constructor
  · rintro ⟨a,rfl⟩ i -
    exact (p i).range.le ⟨_,rfl⟩
  · intro hb
    choose a ha using fun i => (p i).range.ge (hb i trivial)
    exact ⟨blockEquiv e G a, (toFactorTuple_equiv ..).trans (funext ha)⟩

/-- Block product projection, central as well. -/
def projBlock : CentralProj (blockGroup e G) (blockGroup d H) where
  hom := (blockGL d).comp (toFactorTuple e p)
  regular := (regular_blockGL d).comp (regular_toFactorTuple e p)
  rat := (equivariant_blockGL d ℚ).comp_rationalOn (rationalOn_toFactorTuple e p)
  range := by rw [MonoidHom.range_comp, range_toFactorTuple, blockGroup]
  central := by
    intro a ha
    have hk : toFactorTuple e p a = 1 :=
      blockGL_injective d (ha.trans (map_one _).symm)
    rw [Subgroup.mem_center_iff]
    intro b
    apply (blockEquiv e G).symm.injective
    rw [map_mul, map_mul]
    funext i
    exact Subgroup.mem_center_iff.mp ((p i).central (congrFun hk i)) _

lemma toFactorTuple_val (a : ∀ i, GL (n i) ℂ)
    (ha : blockGL e a ∈ blockGroup e G) :
    toFactorTuple e p ⟨_,ha⟩ = fun i => (p i).proj (a i) := by
  let b i : G i := ⟨_,(blockGL_mem _ _ _).mp ha i⟩
  exact (toFactorTuple_equiv e p b).trans (funext fun i => ((p i).proj_coe _).symm)

lemma projBlock_val (a : ∀ i, GL (n i) ℂ) (ha : ∀ i, a i ∈ G i) :
    (projBlock e d p).proj (blockGL e a) =
      blockGL d (fun i => (p i).proj (a i)) :=
  ((projBlock e d p).proj_coe ⟨_,(blockGL_mem e G a).mpr ha⟩).trans
    (congrArg (blockGL d) (toFactorTuple_val ..))

variable (M : ∀ i, Match (G i) (H i))

/-- Product match. -/
def matchBlock [StructureTheory] :
    Match (blockGroup e G) (blockGroup d H) where
  index := Σ i, (M i).index
  adj := blockGroup (.refl _) (fun i => (M i).adj)
  qadj := qRed_block _ (fun i => (M i).qadj)
  left := projBlock e (.refl _) (fun i => (M i).left)
  right := projBlock d (.refl _) (fun i => (M i).right)

lemma matchBlock_proj [StructureTheory]
    (a : ∀ i, GL (n i) ℂ) (b : ∀ i, GL (m i) ℂ)
    (ha : ∀ i, a i ∈ G i) (hb : ∀ i, b i ∈ H i)
    (h : ∀ i, (M i).left.proj (a i) = (M i).right.proj (b i)) :
    (matchBlock e d M).left.proj (blockGL e a) =
      (matchBlock e d M).right.proj (blockGL d b) :=
  (projBlock_val _ _ _ _ ha).trans ((congrArg _ (funext h)).trans
    (projBlock_val _ _ _ _ hb).symm)

/-! ### Tuple MT -/

lemma map_tupleMT (x : ∀ i, HMap (n i)) :
    (tupleMT x).map (blockGL e) = mt (blockH e x) := by
  rw [tupleMT, (regular_blockGL e).map_zSubgroupClosureOver (equivariant_blockGL e ℚ),
    ← Set.range_comp]
  rfl

omit [DecidableEq I] in
lemma eval_tupleMT (x : ∀ i, HMap (n i)) (i : I) :
    (tupleMT x).map (Pi.evalMonoidHom _ i) = mt (x i) := by
  rw [tupleMT, Regular.map_zSubgroupClosureOver, ← Set.range_comp]
  · rfl
  · exact regular_apply i
  · exact fun _ _ _ => rfl

omit [Fintype I] [DecidableEq I] in
lemma tupleMT_mem (q : ∀ i, QRed (G i)) (hx : ∀ i s, x i s ∈ G i)
    {a} (ha : a ∈ tupleMT x) : ∀ i, a i ∈ G i := by
  have : tupleMT x ≤ Subgroup.pi Set.univ G :=
    zSubgroupClosureOver_minimal
      (Set.range_subset_iff.mpr fun s => (Subgroup.mem_pi _).mpr fun i _ => hx i s)
      (zClosed_pi fun i => (q i).closed) (definedOver_pi fun i => (q i).rational)
  exact fun i => (Subgroup.mem_pi _).mp (this ha) i trivial

omit [DecidableEq I] in
lemma image_tupleMT (q : ∀ i, QRed (G i)) (hx : ∀ i s, x i s ∈ G i) :
    (fun a i => (p i).proj (a i)) '' (tupleMT x : Set (∀ i, GL (n i) ℂ)) =
      (tupleMT (fun i => (p i).push (x i)) : Set (∀ i, GL (m i) ℂ)) := by
  let L := Subgroup.pi Set.univ G
  let a (s) : L := ⟨fun i => x i s, (Subgroup.mem_pi _).mpr fun i _ => hx i s⟩
  let ev (i) : L →* G i :=
    ((Pi.evalMonoidHom _ i).comp L.subtype).codRestrict _
      (fun b => (Subgroup.mem_pi _).mp b.property i trivial)
  let f : L →* ∀ i, GL (m i) ℂ :=
    MonoidHom.pi fun i => (p i).hom.comp (ev i)
  have hf : Regular f := regular_pi fun i =>
    (p i).regular.comp (regular_subtype_iff.mpr ((regular_apply i).comp regular_subtype_val))
  have hrat : RationalOn ℚ f := rationalOn_pi_iff.mpr fun i =>
    (p i).rat.comp (f := ev i) (fun _ _ _ _ _ => rfl)
  have he (b : L) : (fun i => (p i).proj (b.val i)) = f b :=
    funext fun i => (p i).proj_coe (ev i b)
  have eq : ((tupleMT x).subgroupOf L).map f = tupleMT (fun i => (p i).push (x i)) := by
    have e0 := hf.map_zSubgroupClosureOver_on hrat (zClosed_pi fun i => (q i).closed)
      (definedOver_pi fun i => (q i).rational) (Set.range a)
    rw [← Set.range_comp, ← Set.range_comp,
      show f ∘ a = (fun s i => (p i).push (x i) s) from
        funext fun s => (he (a s)).symm] at e0
    exact e0
  rw [← eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨b,hb,rfl⟩
    have hb' : b ∈ L := (Subgroup.mem_pi _).mpr fun i _ => tupleMT_mem q hx hb i
    exact ⟨⟨b,hb'⟩,hb,(he ⟨b,hb'⟩).symm⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact ⟨_,hb,he b⟩

omit [DecidableEq I] in
/-- Compatibility of tuple MT through the adapters. -/
lemma jointMatch [Domains] (F : I → Setup) : JointMatch F := by
  let G i := (F i).G
  let x i := ((F i).A.ident (F i).τ).val
  let H i := (F i).A.H
  let y i := symH (F i).τ.val
  have q : ∀ i, QRed (G i) := fun i => (F i).A.datum.qred
  have hx : ∀ i s, x i s ∈ G i := fun i => ((F i).A.datum_at (F i).τ).hodge.mem
  have r : ∀ i, QRed (H i) := fun i => (F i).A.sym.qred
  have hy : ∀ i s, y i s ∈ H i := fun i => ((F i).A.sym_at (F i).τ).mem
  refine ⟨fun _ ha => tupleMT_mem q hx ha, fun _ hb => tupleMT_mem r hy hb, ?_⟩
  rw [origMT, jointMT, image_tupleMT _ q hx, image_tupleMT _ r hy]
  exact congrArg (fun z => SetLike.coe (tupleMT z)) (funext fun i => (F i).A.ident_fits _)

variable {g : I → ℕ} (τ : ∀ i, Mat (g i))

abbrev tupleSymMT : Subgroup (∀ i, GL (Idx (g i)) ℂ) :=
  tupleMT (fun i => symH (τ i))

variable [Domains]

lemma symMT_tauSum (h : ∀ i, IsSiegel (τ i)) :
    symMT (tauSum τ) = (tupleSymMT τ).map (blockGL (stdSym g)) := by
  rw [symMT, symH_tauSum _ τ h, tupleSymMT, map_tupleMT]

private lemma cm_iff [LieTheory] {g : ℕ} {τ : Mat g} (h : IsSiegel τ) :
    IsCMPoint τ ↔ ∀ a ∈ symMT τ, ∀ b ∈ symMT τ, a * b = b * a := by
  rw [Domains.cm h]
  refine ⟨fun h _ ha _ hb => h.commute ha hb, fun hc => ?_⟩
  have q := (Domains.sym_mt h).qred
  have he : subgroupCenter (symMT τ) = symMT τ := by
    ext a
    rw [mem_subgroupCenter]
    exact ⟨And.left, fun ha => ⟨ha,fun b hb => hc b hb _ ha⟩⟩
  have hd := q.closed.lieMore.diagonalizable_center q.reductive
  rw [he] at hd
  exact ⟨q.closed,q.connected,hd⟩

lemma cm_tauSum [LieTheory] (h : ∀ i, IsSiegel (τ i)) :
    IsCMPoint (tauSum τ) ↔ ∀ i, IsCMPoint (τ i) := by
  simp only [cm_iff (isSiegel_tauSum _ τ h), cm_iff (h _), symMT_tauSum τ h]
  have hi (i) : (tupleSymMT τ).map (Pi.evalMonoidHom _ i) = symMT (τ i) :=
    eval_tupleMT _ _
  simp only [← hi]
  constructor
  · rintro h i _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have he := h _ ⟨_,ha,rfl⟩ _ ⟨_,hb,rfl⟩
    rw [← map_mul, ← map_mul] at he
    exact congrFun (blockGL_injective _ he) i
  · rintro h _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg _ (funext fun i => h i _ ⟨_,ha,rfl⟩ _ ⟨_,hb,rfl⟩)

/-! ### Siegel blocks of groups: common-similitude interface

We don't take the entire product on the symplectic side: it might
not preserve the form up to a *common* scalar. The following API
allows any suitable subgroup containing the derived group.
-/

variable {S : ∀ i, Subgroup (GL (Idx (g i)) ℂ)}
  {K : Subgroup (GL (Idx (genus g)) ℂ)}

/-- Containment between the derived group and full group of the product. -/
structure Sandwiched (S : ∀ i, Subgroup (GL (Idx (g i)) ℂ))
    (K : Subgroup (GL (Idx (genus g)) ℂ)) : Prop where
  lower : ⁅blockGroup (stdSym g) S, blockGroup (stdSym g) S⁆ ≤ K
  upper : K ≤ blockGroup (stdSym g) S

lemma isGSp_commutator_block (h : ∀ i, SymGroup (S i) (τ i)) :
    ∀ a ∈ ⁅blockGroup (stdSym g) S, blockGroup (stdSym g) S⁆, IsGSp a := by
  rw [commutator_block]
  intro a ha
  obtain ⟨b,hb,rfl⟩ := (mem_blockGroup _ _ _).mp ha
  refine ⟨1, ?_⟩
  rw [Units.val_one, one_smul, J_block, val_blockGL, transpose_blocks,
    mul_blocks, mul_blocks]
  exact congrArg _ (funext fun i => Domains.sym_der (h i) (hb i))

lemma symH_tauSum_mem (h : ∀ i, SymGroup (S i) (τ i)) (s) :
    symH (tauSum τ) s ∈ blockGroup (stdSym g) S := by
  rw [symH_tauSum _ τ (fun i => (h i).siegel)]
  exact (blockGL_mem ..).mpr fun i => (h i).mem s

lemma loc_sandwich (hk : Sandwiched S K) (h : ∀ i, SymGroup (S i) (τ i))
    (h' : SymGroup K (tauSum τ)) (z : Mat (genus g)) :
    z ∈ loc (lieLoc K) ↔
      ∃ t, (∀ i, t i ∈ loc (lieLoc (S i))) ∧ tauSum t = z := by
  constructor
  · intro hz
    obtain ⟨u,hu,hr,he⟩ := Domains.sym_transitive h' hz
    have hb := Subgroup.commutator_mono hk.upper hk.upper hu
    rw [commutator_block] at hb
    obtain ⟨a,ha,rfl⟩ := (mem_blockGroup _ _ _).mp hb
    rw [isRationalPoint_blockGL] at hr
    choose t ht het using fun i => Domains.sym_transport (h i) (ha i) (hr i)
    have he' : symH (tauSum t) = symH z := by
      rw [← he, symH_tauSum _ t (fun i => (ht i).1),
        symH_tauSum _ τ (fun i => (h i).siegel), conjH_block]
      exact congrArg _ (funext het).symm
    refine ⟨t,ht,?_⟩
    have ht' := isSiegel_tauSum _ t (fun i => (ht i).1)
    apply ht'.inj hz.1
    apply Matrix.map_injective Complex.ofReal_injective
    exact (Domains.symH_I ht').symm.trans ((congrArg Units.val (congrFun he' _)).trans
      (Domains.symH_I hz.1))
  · rintro ⟨t,ht,rfl⟩
    choose a ha _ het using fun i => Domains.sym_transitive (h i) (ht i)
    have hau : blockGL (stdSym g) a ∈ K := by
      apply hk.lower
      rw [commutator_block]
      exact (blockGL_mem ..).mpr ha
    have he : conjH (blockGL (stdSym g) a) (symH (tauSum τ)) = symH (tauSum t) := by
      rw [symH_tauSum _ t (fun i => (ht i).1),
        symH_tauSum _ τ (fun i => (h i).siegel), conjH_block]
      exact congrArg _ (funext het)
    refine Domains.sym_loc ⟨h'.qred, h'.sim,
      isSiegel_tauSum _ t (fun i => (ht i).1), fun s => ?_⟩
    rw [← he]
    exact K.mul_mem (K.mul_mem hau (h'.mem s)) (K.inv_mem hau)

open Analytic

section Hol

omit [Domains]

lemma holAt_mat_iff {X : Type} [TopologicalSpace X] [Plots X]
    {g : ℕ} {x : X} {f : X → Mat g} :
    HolAt f x ↔ ∀ i j, HolAt (fun t => f t i j) x := by
  have h : HolAt (fun t i j => f t i j) x ↔ ∀ i j, HolAt (fun t => f t i j) x := by
    simp only [regAt_pi]
  exact h

variable {D : ∀ i, Loc (g i)} {D' : Loc (genus g)}
  (e : (∀ i, Dom (D i)) ≃ Dom D')
  (he : ∀ t, (e t).val = tauSum (g := g) (fun i => (t i).val))
include he

lemma sum_holAt (t) : HolAt e t := by
  rw [regAt_subtype, holAt_mat_iff]
  simp_rw [he, tauSum, block]
  intro x y
  obtain ⟨⟨i,x⟩,rfl⟩ := (std g).surjective x
  obtain ⟨⟨j,y⟩,rfl⟩ := (std g).surjective y
  rcases eq_or_ne i j with rfl|h
  · simp_rw [blocks_apply_eq]
    exact holAt_mat_iff.mp
      (regAt_subtype_val.comp (regAt_apply i)) x y
  · simp_rw [blocks_apply_ne _ _ _ _ _ h]
    exact regAt_const

lemma sum_symm_holAt (z) : HolAt e.symm z := by
  rw [regAt_pi]
  intro i
  rw [regAt_subtype, holAt_mat_iff]
  intro x y
  have h (z : Dom D') :
      (e.symm z i).val x y = z.val (std g ⟨i,x⟩) (std g ⟨i,y⟩) := by
    obtain ⟨t,rfl⟩ := e.surjective z
    rw [Equiv.symm_apply_apply, he]
    rw [tauSum, block, blocks_apply_eq]
  simp_rw [h]
  exact holAt_mat_iff.mp regAt_subtype_val _ _

lemma sum_holIsoAt (t) : HolIsoAt e t :=
  ⟨sum_holAt e he t, e.symm, sum_symm_holAt e he _,
    Filter.Eventually.of_forall e.left_inv,
    Filter.Eventually.of_forall e.right_inv⟩

lemma sum_symm_holIsoAt (z) : HolIsoAt e.symm z :=
  ⟨sum_symm_holAt e he _, e, sum_holAt e he _,
    Filter.Eventually.of_forall e.right_inv,
    Filter.Eventually.of_forall e.left_inv⟩

end Hol

lemma sandwich_sum (hk : Sandwiched S K) (h : ∀ i, SymGroup (S i) (τ i))
    (h' : SymGroup K (tauSum τ)) :
    ∃ sum : (∀ i, Dom (lieLoc (S i))) ≃ₜ Dom (lieLoc K),
      ∀ t, (sum t).val = tauSum (g := g) (fun i => (t i).val) := by
  let e : (∀ i, Dom (lieLoc (S i))) ≃ Dom (lieLoc K) :=
    Equiv.ofBijective
      (fun t => ⟨tauSum (fun i => (t i).val),
        (loc_sandwich τ hk h h' _).mpr ⟨_, fun i => (t i).property, rfl⟩⟩)
      ⟨fun a b h => funext fun i => Subtype.ext
        (congrFun (blocks_injective (std g) (std g) (congrArg Subtype.val h)) i),
      by
        rintro ⟨z,hz⟩
        obtain ⟨t,ht,rfl⟩ := (loc_sandwich τ hk h h' _).mp hz
        exact ⟨fun i => ⟨_,ht i⟩,rfl⟩⟩
  exact ⟨⟨e, continuous_iff_continuousAt.mpr fun t => (sum_holAt e (fun _ => rfl) t).continuousAt,
    continuous_iff_continuousAt.mpr fun t => (sum_symm_holAt e (fun _ => rfl) t).continuousAt⟩,
    fun _ => rfl⟩

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Joint
