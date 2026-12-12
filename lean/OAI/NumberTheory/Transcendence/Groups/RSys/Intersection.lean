module

public import OAI.NumberTheory.Transcendence.Groups.RSys.IntersectionDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Translation
public import Mathlib.Algebra.Algebra.Epi
import OAI.NumberTheory.Transcendence.Groups.RSys.TranslationFibers
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Period intersection

Including ring and field linear disjointness over the common category,
for any tensor subcategories in any category with generic comparisons.
Core of paper 1, `thm:K-intersection`.

* For field linear disjointness we use the conjugates criterion.
  In a relation between two period rings, translate the periods on
  just one side by a field automorphism fixing the common category's periods.
  This works since we can patch the identity on one group and the jump on the
  other group to an element of the joint group, by Goursat.
* For ring linear disjointness, apply the field result, using flatness.
  The latter property at finite level is in `Translation`.
-/

@[expose] public noncomputable section

open TensorProduct

namespace Subalgebra

lemma LinearDisjoint.restrictScalars_of_epi (R : Type*) [CommRing R] {S T : Type*}
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsEpi R S]
    {A B : Subalgebra S T} (h : A.LinearDisjoint B) :
    (A.restrictScalars R).LinearDisjoint (B.restrictScalars R) := by
  let e : A ⊗[R] B ≃ₗ[S] A ⊗[S] B :=
    (AlgebraTensorModule.cancelBaseChange R S S A B).symm ≪≫ₗ
      TensorProduct.congr (.refl S A) (lid' R S B)
  let g : A ⊗[R] B →ₗ[R] T :=
    ((A.restrictScalars R).mulMap (B.restrictScalars R)).toLinearMap
  have he (x : A ⊗[R] B) : A.mulMap B (e x) = g x := by
    induction x with
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, map_add]
    | tmul a b =>
      have : e (a ⊗ₜ b) = a ⊗ₜ b := by simp [e]
      rw [this]
      rfl
  rw [linearDisjoint_iff_injective] at h ⊢
  exact fun _ _ hx => e.injective (h ((he _).trans (hx.trans (he _).symm)))

variable {k T : Type*} [Field k] [Field T] [Algebra k T]
variable {R A B : Subalgebra k T} {E F : IntermediateField k T}

private lemma flat_restrict {D L : Type*} [CommRing D] [Field L]
    [Algebra D L] [Algebra D T] [Algebra L T] [IsScalarTower D L T]
    [Module.Flat D L] (S : Subalgebra L T) :
    Module.Flat D (S.restrictScalars D) :=
  Module.Flat.trans D L S

lemma LinearDisjointOver.of_fraction
    (ha : R ≤ A) (hb : R ≤ B)
    (hE : A ≤ E.toSubalgebra) (hF : B ≤ F.toSubalgebra)
    (h : IntermediateField.LinearDisjointOver
      (IntermediateField.adjoin k (R : Set T)) E F)
    (hf : Module.Flat R (extendScalars ha)) :
    LinearDisjointOver R A B := by
  let L := IntermediateField.adjoin k (R : Set T)
  have hL : R ≤ L.toSubalgebra := IntermediateField.subset_adjoin ..
  let : Algebra R L := (inclusion hL).toAlgebra
  have : IsScalarTower R L T := .of_algebraMap_eq' rfl
  have : IsFractionRing R L := by
    have : FaithfulSMul R L := inclusion.faithfulSMul hL
    apply IsFractionRing.of_field
    rintro ⟨z, hz⟩
    rw [IntermediateField.mem_adjoin_iff_div, Algebra.adjoin_eq] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl⟩
  have : Module.Flat R L := IsLocalization.flat L (nonZeroDivisors R)
  let F' : Subalgebra L T := (IntermediateField.extendScalars h.le_right).toSubalgebra
  have : Module.Flat R (F'.restrictScalars R) := flat_restrict F'
  have hh := (IntermediateField.linearDisjoint_iff'.mp h.disjoint).restrictScalars_of_epi R
  exact ⟨ha, hb, hh.of_le_of_flat_right hE hF⟩

end Subalgebra

namespace Subalgebra

/-- To prove flatness of A ⊆ B it suffices to capture arbitrary finite tuples
in flat subextensions. -/
lemma flat_of_capture {k T : Type*} [CommRing k] [CommRing T] [Algebra k T]
    {A B : Subalgebra k T} (h : A ≤ B)
    (hc : ∀ (n : ℕ) (a b : Fin n → T), (∀ i, a i ∈ A) → (∀ i, b i ∈ B) →
      ∃ (A' B' : Subalgebra k T) (h' : A' ≤ B'), A' ≤ A ∧ B' ≤ B ∧
        (∀ i, a i ∈ A') ∧ (∀ i, b i ∈ B') ∧ Module.Flat A' (extendScalars h')) :
    Module.Flat A (extendScalars h) := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro n a b he
  obtain ⟨A', B', h', hA, hB, ha, hb, hf⟩ :=
    hc n (fun i => (a i).val) (fun i => (b i).val)
      (fun _ => Subtype.property _) (fun i => (b i).property)
  let a' (i) : A' := ⟨_, ha i⟩
  let b' (i) : extendScalars h' := ⟨_, hb i⟩
  have he' : ∑ i, a' i • b' i = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero]
    have := congrArg Subtype.val he
    rw [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero] at this
    exact this
  obtain ⟨m, d, y, hy, hd⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero he'
  refine ⟨m, fun i j => inclusion hA (d i j), fun i => inclusion hB (y i), ?_, ?_⟩
  · intro i
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have := congrArg Subtype.val (hy i)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    exact this
  · intro j
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero]
    have := congrArg Subtype.val (hd j)
    rw [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero] at this
    exact this

end Subalgebra

namespace OAI.NumberTheory.Transcendence.Groups.RSys

universe u

variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}

namespace Pred

variable {p q r : Pred K I}

lemma GenericCategory.of_le (hp : p.GenericCategory) (hq : q.TensorClosed) (hle : q ≤ p) :
    q.GenericCategory where
  toTensorClosed := hq
  generic _ _ _ _ h := hp.generic (apply_le hle h)

/-! ## Flatness and contraction -/

open Subalgebra in
lemma GenericCategory.flat (hp : p.GenericCategory) (hq : q.TensorClosed) (hle : q ≤ p) :
    Module.Flat q.periodRing (extendScalars (periodRing_mono hle)) := by
  apply flat_of_capture
  intro l a b ha hb
  obtain ⟨_, X, hX, ha⟩ := hq.capture_periodRing a ha
  obtain ⟨_, Y, hY, hb⟩ := hp.toTensorClosed.capture_periodRing b hb
  have hxy := hp.sum (apply_le hle hX) hY
  have hx := generatedBy_sum_left X Y
  refine ⟨_, _, hx.matrixAlg_le,
    matrixAlg_le_periodRing hX, matrixAlg_le_periodRing hxy, ha,
    fun i => (generatedBy_sum_right X Y).matrixAlg_le (hb i), ?_⟩
  let := hx.palgAlgebra
  have := hx.faithfullyFlat (hp.generic hxy)
  exact inferInstanceAs (Module.Flat X.palg (X.sum Y).palg)

lemma GenericCategory.contract (hp : p.GenericCategory) (hq : q.TensorClosed) (hle : q ≤ p) :
    p.periodRing ⊓ q.periodField.toSubalgebra = q.periodRing := by
  refine le_antisymm ?_ (le_inf (periodRing_mono hle) q.periodRing_le_periodField)
  rintro x ⟨ha, hb⟩
  obtain ⟨_, X, hX, ha⟩ := hp.toTensorClosed.capture_periodRing (fun _ : Unit => x) (fun _ => ha)
  obtain ⟨_, Y, hY, hb⟩ := hq.capture_periodField (fun _ : Unit => x) (fun _ => hb)
  apply matrixAlg_le_periodRing hY
  exact ((generatedBy_sum_right X Y).contract_palg
    (hp.generic (hp.sum hX (apply_le hle hY)))).le ⟨(generatedBy_sum_left X Y).matrixAlg_le (ha ()), hb ()⟩

end Pred

/-! ## Transport a relation -/

variable {ι : Type} [Fintype ι]

lemma exists_palg_multiples {a : ι → ℂ} (ha : ∀ i, a i ∈ X.pfld) :
    ∃ (s : ℂ) (_ : s ≠ 0) (x : ι → X.palg), ∀ i, (x i).val = s * a i := by
  let := X.pfldAlgebra
  have := X.isFractionRing
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors X.palg) (fun i => (⟨_, ha i⟩ : X.pfld))
  choose x hx using hs
  exact ⟨s.val.val, fun h => nonZeroDivisors.ne_zero s.property (Subtype.ext h),
    x, fun i => congrArg Subtype.val (hx i)⟩

lemma Generic.translate_relation (h : (X.sum Y).Generic) {σ : GalC} (hσ : Fixes σ K)
    (hg : glSum (1, Y.jump σ) ∈ (X.sum Y).group)
    (x : ι → X.palg) (y : ι → Y.palg) (he : ∑ i, (y i).val * (x i).val = 0) :
    ∑ i, σ (y i).val * (x i).val = 0 := by
  let g : (X.sum Y).group := ⟨_, hg⟩
  have hx := generatedBy_sum_left X Y
  have hy := generatedBy_sum_right X Y
  have e : ∑ i, hy.palgHom (y i) * hx.palgHom (x i) = 0 := by
    apply Subtype.ext
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_zero,
      GeneratedBy.palgHom_val, he]
  have hgx : hx.proj g = 1 := Subtype.ext (proj_glSum_left _ _ _ hg)
  have hgy : hy.proj g = ⟨_, Y.jump_mem_group hσ⟩ := Subtype.ext (proj_glSum_right _ _ _ hg)
  have hh := congrArg (point g) (congrArg h.translate e)
  simp only [map_sum, map_mul, map_zero] at hh
  simpa only [point_apply, GeneratedBy.translate_inclusion_val, hgx, hgy,
    Generic.translate_one, (hy.generic h).translate_jump hσ] using hh

lemma Generic.translate_field_relation (h : (X.sum Y).Generic) {σ : GalC} (hσ : Fixes σ K)
    (hg : glSum (1, Y.jump σ) ∈ (X.sum Y).group) {a b : ι → ℂ}
    (ha : ∀ i, a i ∈ X.pfld) (hb : ∀ i, b i ∈ Y.pfld) (he : ∑ i, b i * a i = 0) :
    ∑ i, σ (b i) * a i = 0 := by
  obtain ⟨s, hs, x, hx⟩ := exists_palg_multiples ha
  obtain ⟨t, ht, y, hy⟩ := exists_palg_multiples hb
  have e := h.translate_relation hσ hg x y (by
    simp only [hy, hx, mul_mul_mul_comm t _ s, ← Finset.mul_sum, he, mul_zero])
  simp only [hy, hx, map_mul, mul_mul_mul_comm (σ t) _ s, ← Finset.mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero ((map_ne_zero σ).mpr ht) hs)

namespace Pred

lemma periodRing_sup (q r : Pred K I) :
    periodRing (q ⊔ r) = periodRing q ⊔ periodRing r := by
  refine le_antisymm (periodRing_le_iff.mpr ?_) (sup_le
    (periodRing_mono le_sup_left) (periodRing_mono le_sup_right))
  rintro _ _ _ _ (h | h)
  · exact (matrixAlg_le_periodRing h).trans le_sup_left
  · exact (matrixAlg_le_periodRing h).trans le_sup_right

lemma periodField_sup (q r : Pred K I) :
    periodField (q ⊔ r) = periodField q ⊔ periodField r := by
  refine le_antisymm (periodField_le_iff.mpr ?_) (sup_le
    (periodField_mono le_sup_left) (periodField_mono le_sup_right))
  rintro _ _ _ _ (h | h)
  · exact (matrixField_le_periodField h).trans le_sup_left
  · exact (matrixField_le_periodField h).trans le_sup_right

variable [Goursat.{u}] {p q r : Pred K I}

lemma pair_one_jump (hq : q.TensorClosed) (hr : r.TensorClosed)
    (hx : q X) (hy : r Y)
    {σ : GalC} (hσ : Fixes σ (periodField (q ⊓ r))) :
    glSum (1, Y.jump σ) ∈ (X.sum Y).group := by
  rw [Goursat.criterion]
  intro _ _ _ Z hzx hzy
  have hz : (q ⊓ r) Z := ⟨hq.generatedBy hx hzx, hr.generatedBy hy hzy⟩
  have hzσ : Fixes σ Z.pfld := fun x => hσ ⟨_, matrixField_le_periodField hz x.property⟩
  refine ⟨_, ?_, (mem_joint Y Z).mp (jump_mem_joint _ _ (hσ.of_tower K))⟩
  rw [Z.jump_eq_one_of_pfld hzσ, ← mem_joint]
  exact (X.joint Z).one_mem

namespace GenericCategory

variable (hp : p.GenericCategory) (hq : q.TensorClosed) (hr : r.TensorClosed)
  (hqp : q ≤ p) (hrp : r ≤ p)
include hp hq hr hqp hrp

lemma conjugate_relation {a b : ι → ℂ}
    (ha : ∀ i, a i ∈ q.periodField) (hb : ∀ i, b i ∈ r.periodField)
    (he : ∑ i, b i * a i = 0) {σ : GalC} (hσ : Fixes σ (periodField (q ⊓ r))) :
    ∑ i, σ (b i) * a i = 0 := by
  obtain ⟨_, X, hx, ha⟩ := hq.capture_periodField a ha
  obtain ⟨_, Y, hy, hb⟩ := hr.capture_periodField b hb
  exact (hp.generic (hp.sum (apply_le hqp hx) (apply_le hrp hy))).translate_field_relation
    (hσ.of_tower K) (pair_one_jump hq hr hx hy hσ) ha hb he

theorem field_ld :
    IntermediateField.LinearDisjointOver (periodField (q ⊓ r)) q.periodField r.periodField := by
  refine ⟨periodField_mono inf_le_left, periodField_mono inf_le_right, ?_⟩
  let L := periodField (q ⊓ r)
  let B : IntermediateField L ℂ :=
    IntermediateField.extendScalars (periodField_mono (inf_le_right (a := q) (b := r)))
  let b := Module.Free.chooseBasis L B
  refine IntermediateField.LinearDisjoint.of_basis_right b (linearIndependent_iff'.mpr ?_)
  have li : LinearIndependent L (fun i => (b i).val) :=
    b.linearIndependent.map' B.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  intro s a he i hi
  apply Subtype.ext
  apply eq_zero_of_conjugates li (a := fun i => (a i).val) _ i hi
  intro σ hσ
  rw [← Finset.sum_attach]
  refine hp.conjugate_relation hq hr hqp hrp (ι := s)
    (fun i => (a i).property) (fun i => (b i).property) ?_ hσ
  rw [← Finset.sum_attach] at he
  refine Eq.trans (Finset.sum_congr ?_ ?_) he
  · exact Finset.attach_eq_univ.symm
  · exact fun i _ => mul_comm _ _

theorem intersect : Intersect q r := by
  have ld := hp.field_ld hq hr hqp hrp
  have hi := ld.inf_eq
  have gq := hp.of_le hq hqp
  have hd := hq.inf hr
  refine
    { field_ld := ld
      field_inf := hi
      ring_ld := Subalgebra.LinearDisjointOver.of_fraction
        (periodRing_mono inf_le_left) (periodRing_mono inf_le_right)
        q.periodRing_le_periodField r.periodRing_le_periodField ld (gq.flat hd inf_le_left)
      ring_inf := ?_
      field_sup := by rw [periodField_generate, periodField_sup]
      ring_sup := by rw [periodRing_generate, periodRing_sup]
      singly := fun h => h.elim
        (fun h => Goursat.singly_generated hd h inf_le_left)
        (fun h => Goursat.singly_generated hd h inf_le_right) }
  refine le_antisymm ?_ (le_inf (periodRing_mono inf_le_left) (periodRing_mono inf_le_right))
  rintro x ⟨hx, hx'⟩
  exact (gq.contract hd inf_le_left).le ⟨hx, hi.le
    ⟨q.periodRing_le_periodField hx, r.periodRing_le_periodField hx'⟩⟩

end GenericCategory
end Pred

theorem IntersectionTheory.assemblyStep [Goursat.{u}] : IntersectionTheory.{u} where
  has hp := ⟨hp.toTensorClosed, hp.intersect, hp.contract⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
