module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.PolynomialFlags
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Triangular
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Operators on polynomial flags

Vector coordinates represent scalar inputs, a polynomial input and
polynomial outputs. The translation changes the argument by a negative
shift. Cross blocks implement Hasse operators with multiplier polynomials,
and the degree bound makes truncation unnecessary.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

open PolyAction MvPolynomial Matrix

variable {Q A B : Type*} [CommRing A] [CommRing B]

section

variable [Fintype Q] [DecidableEq Q] {d : ℕ} (v : Q → A)

lemma center_apply (i j : Mon Q d) :
    center d v i j = j.val.choose i.val * monoEval (j.val - i.val) (-v) :=
  affMat_shift_apply ..

@[simp] lemma center_self (i : Mon Q d) :
    center d v i i = 1 := affMat_shift_diag ..

lemma center_zero_of_not_le {i j : Mon Q d} (h : ¬ i.val ≤ j.val) :
    center d v i j = 0 := affMat_shift_eq_zero _ h

lemma center_zero_of_degree {i j : Mon Q d} (hij : i ≠ j)
    (h : j.val.degree ≤ i.val.degree) :
    center d v i j = 0 := (affMat_shift_of_degree_le _ h).trans (ite_eq_right hij.symm)

lemma center_raises {i j : Mon Q d} (hij : i ≠ j) (h : center d v i j ≠ 0) :
    i.val.degree < j.val.degree :=
  lt_of_not_ge fun hge => h (center_zero_of_degree _ hij hge)

lemma fromCoeffs_center (c : Mon Q d → A) :
    fromCoeffs (center d v *ᵥ c) = translate (-v) (fromCoeffs c) := by
  rw [center, mulVec_transpose, ← bind₁_affine_fromCoeffs, bind₁_affine_shift]

lemma map_center (d) (φ : A →+* B) :
    (center d v).map φ = center d (φ ∘ v) := by
  rw [center, transpose_map, map_affMat, Matrix.map_one _ φ.map_zero φ.map_one,
    show (φ ∘ (-v)) = -(φ ∘ v) by ext; simp]
  rfl

end

namespace Shape

variable (s : Shape)

section read

def inPoly (x : s.In → A) := fromCoeffs (x ∘ Sum.inr)

def outPoly (y : s.Out → A) (o : s.O) := fromCoeffs (y ∘ Prod.mk o)

lemma inPoly_le (x : s.In → A) : (s.inPoly x).totalDegree ≤ s.d := totalDegree_fromCoeffs _

lemma outPoly_le (y : s.Out → A) (o) : (s.outPoly y o).totalDegree ≤ s.R :=
  totalDegree_fromCoeffs _

lemma coeff_inPoly (x : s.In → A) (i : s.Pin) :
    coeff i.val (s.inPoly x) = x (.inr i) :=
  congrFun (coeffVec_fromCoeffs _) i

lemma coeff_outPoly (y : s.Out → A) (o) (i : Mon s.Q s.R) :
    coeff i.val (s.outPoly y o) = y (o,i) :=
  congrFun (coeffVec_fromCoeffs _) i

lemma in_ext {x x' : s.In → A} (ha : ∀ i, x (.inl i) = x' (.inl i))
    (hb : s.inPoly x = s.inPoly x') : x = x' := by
  funext j; rcases j with i | i
  · exact ha i
  · rw [← s.coeff_inPoly x, hb, s.coeff_inPoly]

lemma out_ext {y y' : s.Out → A} (h : ∀ o, s.outPoly y o = s.outPoly y' o) :
    y = y' := by
  funext j; rcases j with ⟨o,i⟩
  rw [← s.coeff_outPoly y, h, s.coeff_outPoly]

variable (v : s.Q → A) (h : s.Lifts A) (x : s.In → A) (y : s.Out → A)

lemma inPoly_inMat : s.inPoly (s.inMat v *ᵥ x) =
    translate (-(v ∘ s.sel)) (s.inPoly x) := by
  simp only [inMat, fromBlocks_mulVec, zero_mulVec, zero_add]
  exact fromCoeffs_center ..

@[simp] lemma inMat_mulVec_inl (i) : (s.inMat v *ᵥ x) (.inl i) = x (.inl i) := by
  simp [inMat, fromBlocks_mulVec]

lemma outPoly_outMat (o) : s.outPoly (s.outMat v *ᵥ y) o = translate (-v) (s.outPoly y o) := by
  rw [outPoly, outPoly, ← fromCoeffs_center]
  congr 1
  funext i
  simp [mulVec, dotProduct, Fintype.sum_prod_type, outMat_apply, ite_mul]

def applyOp (h : s.Lifts A) (o : s.O) (x : s.In → A) : MvPolynomial s.Q A :=
  (∑ i : s.S, C (x (.inl i)) * h o (.inl i)) + s.polyOp h o (s.inPoly x)

lemma applyOp_eq (o) : s.applyOp h o x = ∑ i, x i • s.spoke h o i := by
  simp only [applyOp, inPoly, fromCoeffs_apply, map_sum, Function.comp_apply,
    Fintype.sum_sum_type, spoke_inl, spoke_inr]
  congr 1
  · simp [smul_eq_C_mul]
  · simp [← map_smul]

lemma cross_mulVec (j) : (s.cross h *ᵥ x) j = coeff j.2.val (s.applyOp h j.1 x) := by
  change (s.cross h *ᵥ x) j = (MvPolynomial.lcoeff A j.2.val) (s.applyOp h j.1 x)
  rw [applyOp_eq, map_sum]
  simp [mulVec, dotProduct, cross_apply, mul_comm]

lemma inv_model_mulVec (z : s.Wire → A) :
    (s.model v h)⁻¹.val *ᵥ z =
      Sum.elim
        (s.outMat (-v) *ᵥ (z ∘ Sum.inl) + s.cross h *ᵥ (s.inMat (-v) *ᵥ (z ∘ Sum.inr)))
        (s.inMat (-v) *ᵥ (z ∘ Sum.inr)) := by
  rw [val_inv_model, fromBlocks_mulVec, zero_mulVec, zero_add, mulVec_mulVec]

lemma inv_model_mulVec_in (z : s.Wire → A) :
    ((s.model v h)⁻¹.val *ᵥ z) ∘ Sum.inr = s.inMat (-v) *ᵥ (z ∘ Sum.inr) := by
  rw [inv_model_mulVec]; rfl

lemma inv_model_mulVec_input :
    (s.model v h)⁻¹.val *ᵥ Sum.elim 0 x =
      Sum.elim (s.cross h *ᵥ (s.inMat (-v) *ᵥ x)) (s.inMat (-v) *ᵥ x) := by
  rw [inv_model_mulVec, show Sum.elim (0 : s.Out → A) x ∘ Sum.inl = (0 : s.Out → A) from rfl,
    mulVec_zero, zero_add]; rfl

end read

section degree

lemma spoke_degree {h : s.Lifts A} {o i m} (hm : m ∈ (s.spoke h o i).support) :
    ∃ j n, n ∈ (h o j).support ∧ m.degree + s.level j = n.degree + s.level i := by
  rcases i with i | i
  · exact ⟨.inl i, m, hm, rfl⟩
  rw [spoke_inr, polyOp_apply] at hm
  obtain ⟨j, _, hm⟩ := Finset.mem_biUnion.mp (support_sum hm)
  have hji : j.val ≤ i.val := by
    by_contra h
    simp [hasse_monomial_eq_zero h] at hm
  rw [hasse_monomial, rename_monomial] at hm
  obtain ⟨n, hn, l, hl, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  have hl' : l = (i.val - j.val).mapDomain s.sel :=
    Finset.mem_singleton.mp (support_monomial_subset hl)
  refine ⟨.inr j, n, hn, ?_⟩
  rw [hl', level_inr, level_inr, map_add, Finsupp.degree_mapDomain]
  have := congrArg Finsupp.degree (tsub_add_cancel_of_le hji)
  rw [map_add] at this; omega

lemma low_zero : s.Low (0 : s.Lifts A) := by intro _ _; simp [level_pos]

variable {s} {h k : s.Lifts A}

lemma Low.add (hh : s.Low h) (hk : s.Low k) : s.Low (h+k) :=
  fun o i => (totalDegree_add ..).trans_lt (max_lt (hh o i) (hk o i))

lemma Low.neg (hh : s.Low h) : s.Low (-h) := by
  intro o i
  simpa using hh o i

lemma Low.sub (hh : s.Low h) (hk : s.Low k) : s.Low (h-k) := by
  rw [sub_eq_add_neg]; exact hh.add hk.neg

lemma Low.smul (hh : s.Low h) (b : A) : s.Low (b • h) :=
  fun o i => (totalDegree_smul_le ..).trans_lt (hh o i)

lemma Low.sum {ι : Type*} {t : Finset ι} {f : ι → s.Lifts A}
    (hh : ∀ a ∈ t, s.Low (f a)) :
    s.Low (∑ a ∈ t, f a) := by
  exact Finset.sum_induction _ _ (fun _ _ => Low.add) s.low_zero hh

lemma Low.spoke (hh : s.Low h) (o i) :
    (s.spoke h o i).totalDegree < s.level i := by
  rw [← Nat.le_sub_one_iff_lt (s.level_pos i), totalDegree_le_iff]
  intro m hm
  obtain ⟨j,n,hn,he⟩ := s.spoke_degree hm
  have := (totalDegree_le_iff.mp le_rfl n hn).trans_lt (hh o j)
  omega

lemma Low.applyOp (hh : s.Low h) (o x) :
    (s.applyOp h o x).totalDegree < s.R := by
  have hR : 0 < s.R := s.D_pos.trans_le ((Nat.le_add_right ..).trans s.poly_le)
  rw [applyOp_eq, ← Nat.le_sub_one_iff_lt hR]
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans ?_
  exact (Nat.le_sub_one_iff_lt hR).mpr ((hh.spoke o i).trans_le (s.level_le _))

lemma Low.outPoly_cross (hh : s.Low h) (x o) :
    s.outPoly (s.cross h *ᵥ x) o = s.applyOp h o x := by
  refine coeffVec_ext (s.outPoly_le ..) (hh.applyOp ..).le ?_
  ext i
  rw [coeffVec_apply, coeffVec_apply, coeff_outPoly, cross_mulVec]

lemma grade_lt {i j} : s.grade j < s.grade i ↔ s.idx i < s.idx j := by
  have := s.grade_add_idx i; have := s.grade_add_idx j; omega

lemma Low.cross_raises (hh : s.Low h) {i j} (hij : s.cross h i j ≠ 0) :
    s.grade (.inr j) < s.grade (.inl i) := by
  rw [grade_lt, idx_inl, idx_inr]
  rw [cross_apply] at hij
  exact (totalDegree_le_iff.mp le_rfl _ (mem_support_iff.mpr hij)).trans_lt (hh.spoke ..)

end degree

section change

variable (φ : A →+* B)

def mapLifts : s.Lifts A →+ s.Lifts B where
  toFun h := fun o i => MvPolynomial.map φ (h o i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma mapLifts_apply (h o i) :
    s.mapLifts φ h o i = MvPolynomial.map φ (h o i) := rfl

lemma mapLifts_smul (a : A) (h) :
    s.mapLifts φ (a • h) = (φ a) • s.mapLifts φ h := by
  funext o i; simp [mapLifts_apply, smul_eq_C_mul]

lemma Low.mapLifts {s : Shape} {h : s.Lifts A} (hh : s.Low h) : s.Low (s.mapLifts φ h) := by
  intro o i
  refine lt_of_le_of_lt ?_ (hh o i)
  rw [mapLifts_apply]
  exact totalDegree_le_iff.mpr fun d hd =>
    totalDegree_le_iff.mp le_rfl d (support_map_subset _ _ hd)

lemma map_polyOp (h o p) :
    MvPolynomial.map φ (s.polyOp h o p) =
      s.polyOp (s.mapLifts φ h) o (MvPolynomial.map φ p) := by
  simp only [polyOp_apply, map_sum, map_mul, map_rename, hasse_map, mapLifts_apply]

lemma map_spoke (h o i) :
    MvPolynomial.map φ (s.spoke h o i) = s.spoke (s.mapLifts φ h) o i := by
  cases i
  · rfl
  · simp [map_polyOp]

lemma map_cross (h) : (s.cross h).map φ = s.cross (s.mapLifts φ h) := by
  ext; simp only [Matrix.map_apply, cross_apply, ← coeff_map, map_spoke]

lemma map_outMat (v) : (s.outMat v).map φ = s.outMat (φ ∘ v) := by
  ext
  simp [Matrix.map_apply, outMat_apply, ← map_center, apply_ite φ]

lemma map_inMat (v) : (s.inMat v).map φ = s.inMat (φ ∘ v) := by
  rw [inMat, fromBlocks_map, map_center, inMat, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.map_zero _ φ.map_zero, Matrix.map_zero _ φ.map_zero]
  rfl

lemma map_transMat (v) : (s.transMat v).map φ = s.transMat (φ ∘ v) := by
  rw [transMat, fromBlocks_map, map_outMat, map_inMat, transMat,
    Matrix.map_zero _ φ.map_zero, Matrix.map_zero _ φ.map_zero]

lemma map_trans (v) : GeneralLinearGroup.map φ (s.trans v) = s.trans (φ ∘ v) :=
  Units.ext (s.map_transMat φ v)

lemma map_shearMat (h) : (s.shearMat h).map φ = s.shearMat (s.mapLifts φ h) := by
  simp [shearMat, fromBlocks_map, map_cross,
    Matrix.map_one _ φ.map_zero φ.map_one, Matrix.map_zero _ φ.map_zero]

lemma map_shear (h) : GeneralLinearGroup.map φ (s.shear h) = s.shear (s.mapLifts φ h) :=
  Units.ext (s.map_shearMat φ h)

lemma map_model (v h) :
    GeneralLinearGroup.map φ (s.model v h) = s.model (φ ∘ v) (s.mapLifts φ h) := by
  rw [model, model, map_mul, map_trans, map_shear, map_neg]

lemma map_scaleMat (a) : (s.scaleMat a).map φ = s.scaleMat (φ a) := by
  ext; simp [scaleMat, diagonal_apply, apply_ite φ]

lemma map_scale (a) :
    GeneralLinearGroup.map φ (s.scale a) = s.scale (Units.map φ.toMonoidHom a) :=
  Units.ext (s.map_scaleMat φ _)

lemma map_twist (χ v) :
    GeneralLinearGroup.map φ (s.twist χ v) =
      s.twist (Units.map φ.toMonoidHom χ) (φ ∘ v) := by
  rw [twist, map_mul, map_scale, map_trans, map_inv, twist]

lemma map_res (c a b) : s.mapLifts φ (s.res c a b) = s.res c a (φ b) := by
  funext o i
  simp [mapLifts_apply, res, dot_sum]

lemma map_residue (c a b e) :
    GeneralLinearGroup.map φ (s.residue c a b e) = s.residue c a (φ b) (φ e) := by
  rw [residue, map_shear, mapLifts_smul, map_res, residue]

end change

section shift

/-- Argument shift on supplied polynomials (positive sign). -/
def shift (v : s.Q → A) : s.Lifts A →ₗ[A] s.Lifts A where
  toFun h := fun o i => translate v (h o i)
  map_add' _ _ := by funext o i; simp
  map_smul' _ _ := by funext o i; simp

variable (v : s.Q → A) (h : s.Lifts A)

lemma shift_apply (o i) : s.shift v h o i = translate v (h o i) := rfl

lemma shift_add (w) : s.shift (v+w) h = s.shift v (s.shift w h) := by
  funext o i; exact (translate_translate ..).symm

@[simp] lemma shift_zero : s.shift 0 h = h := by
  funext o i; simp [shift_apply]

lemma Low.shift {s : Shape} {h : s.Lifts A} (hh : s.Low h) (v : s.Q → A) :
    s.Low (s.shift v h) :=
  fun o i => (totalDegree_translate_le ..).trans_lt (hh o i)

lemma translate_polyOp (o p) :
    translate v (s.polyOp h o p) =
      s.polyOp (s.shift v h) o (translate (v ∘ s.sel) p) := by
  have he : (translate v).comp (rename s.sel) =
      (rename s.sel).comp (translate (v ∘ s.sel)) := by ext; simp
  have he' : ∀ g, translate v (rename s.sel g) =
      rename s.sel (translate (v ∘ s.sel) g) := fun g => DFunLike.congr_fun he g
  simp only [polyOp_apply, map_sum, map_mul, he', hasse_translate, shift_apply]

lemma translate_applyOp (o x) :
    translate (-v) (s.applyOp h o x) =
      s.applyOp (s.shift (-v) h) o (s.inMat v *ᵥ x) := by
  simp [applyOp, translate_polyOp, shift_apply, inPoly_inMat]
  rfl

variable {s} {h}

lemma Low.outMat_mul_cross (hh : s.Low h) :
    s.outMat v * s.cross h = s.cross (s.shift (-v) h) * s.inMat v := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply s.out_ext
  intro o
  rw [← mulVec_mulVec, ← mulVec_mulVec, outPoly_outMat, hh.outPoly_cross,
    (hh.shift _).outPoly_cross, translate_applyOp]

lemma Low.trans_mul_shear (hh : s.Low h) :
    s.trans v * s.shear h = s.shear (s.shift (-v) h) * s.trans v := by
  apply Units.ext
  simp [val_trans, val_shear, transMat, shearMat, fromBlocks_multiply, hh.outMat_mul_cross]

lemma Low.model_eq (hh : s.Low h) :
    s.model v h = s.shear (-(s.shift (-v) h)) * s.trans v := by
  rw [model, hh.neg.trans_mul_shear, map_neg]

lemma Low.inv_model_eq (hh : s.Low h) :
    (s.model v h)⁻¹ = s.model (-v) (-(s.shift (-v) h)) := by
  rw [hh.model_eq, model, _root_.mul_inv_rev, trans_neg, shear_neg, neg_neg, inv_inv]

end shift

section triangular

variable (v : s.Q → A)

@[simp] lemma outMat_self (i) : s.outMat v i i = 1 := by simp [outMat_apply]

@[simp] lemma inMat_self (i) : s.inMat v i i = 1 := by cases i <;> simp [inMat]

@[simp] lemma transMat_self (i) : s.transMat v i i = 1 := by cases i <;> simp [transMat]

lemma outMat_raises {i j} (hne : i ≠ j) (hij : s.outMat v i j ≠ 0) :
    s.grade (.inl j) < s.grade (.inl i) := by
  rw [grade_lt, idx_inl, idx_inl]
  rw [outMat_apply] at hij
  split_ifs at hij with he
  · exact center_raises _ (fun h => hne (Prod.ext he h)) hij
  · contradiction

lemma inMat_raises {i j} (hne : i ≠ j) (hij : s.inMat v i j ≠ 0) :
    s.grade (.inr j) < s.grade (.inr i) := by
  rw [grade_lt, idx_inr, idx_inr]
  rcases i with i | i <;> rcases j with j | j
  · simp [inMat, show i ≠ j from fun h => hne (h ▸ rfl)] at hij
  · simp [inMat] at hij
  · simp [inMat] at hij
  · simp [inMat] at hij
    simpa using center_raises _ (fun h : i = j => hne (h ▸ rfl)) hij

lemma model_same (h : s.Lifts A) {i j : s.Wire} (he : i.isLeft = j.isLeft) :
    (s.model v h).val i j = s.transMat v i j := by
  rw [val_model]
  cases i <;> cases j
  · rfl
  · simp at he
  · simp at he
  · rfl

lemma model_self (h : s.Lifts A) (i) :
    (s.model v h).val i i = 1 := by rw [model_same s v h rfl, transMat_self]

lemma model_bot (h : s.Lifts A) (i j) :
    (s.model v h).val (.inr i) (.inl j) = 0 := by rw [val_model]; rfl

variable {s}

lemma Low.model_raises {h : s.Lifts A} (hh : s.Low h) {i j}
    (hne : i ≠ j) (hij : (s.model v h).val i j ≠ 0) :
    s.grade j < s.grade i := by
  rw [val_model] at hij
  rcases i with i | i <;> rcases j with j | j
  · exact s.outMat_raises v (fun h => hne (h ▸ rfl)) hij
  · simp [Matrix.mul_apply] at hij
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    apply (hh.cross_raises (right_ne_zero_of_mul hk)).trans_le
    by_cases he : i = k
    · exact he ▸ le_rfl
    exact (s.outMat_raises _ he (left_ne_zero_of_mul hk)).le
  · simp at hij
  · exact s.inMat_raises v (fun h => hne (h ▸ rfl)) hij

variable (s)

lemma transMat_raises {i j} (hne : i ≠ j) (hij : s.transMat v i j ≠ 0) :
    s.grade j < s.grade i :=
  s.low_zero.model_raises v hne (by simpa [val_trans] using hij)

end triangular

end Shape

section lifts

lemma degree_dot_pow {a m : Q →₀ ℕ} {n : ℕ}
    (hm : m ∈ ((dot a X ^ n : MvPolynomial Q A)).support) :
    m.degree = n := by
  have h : IsHomogeneous (dot a X : MvPolynomial Q A) 1 := by
    rw [dot_sum_support]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (isHomogeneous_X A i).C_mul (a i)
  rw [Finsupp.degree_eq_weight_one]
  have he := h.pow n (mem_support_iff.mp hm)
  rw [one_mul] at he
  exact he

lemma totalDegree_dot_pow (a : Q →₀ ℕ) (n : ℕ) :
    (dot a X ^ n : MvPolynomial Q A).totalDegree ≤ n :=
  totalDegree_le_iff.mpr fun _ h => (degree_dot_pow h).le

variable (r : ℕ)

lemma totalDegree_qLift (t : MonomialWeights Q) (q) :
    (qLift r t q).totalDegree ≤ r - 1 := by
  refine totalDegree_finsetSum_le fun a _ => (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine totalDegree_finsetSum_le fun n hn => (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_dot_pow _ _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hn))

lemma qLift_support {t : MonomialWeights Q} {s : Finset (Q →₀ ℕ)} (h : t.support ⊆ s) (q) :
    qLift r t q =
      ∑ a ∈ s, C (↑(t.coeff a) : ℂ) *
        ∑ j ∈ Finset.range r, C (factor r j (monoEval a q)) * dot a X ^ j :=
  Finset.sum_subset h fun a _ ha => by
    rw [mem_support_iff, not_not] at ha
    simp [ha]

@[simp] lemma qLift_zero (q : Q → ℂ) : qLift r 0 q = 0 := by simp [qLift]

lemma qLift_add (t u : MonomialWeights Q) (q) :
    qLift r (t+u) q = qLift r t q + qLift r u q := by
  classical
  rw [qLift_support r support_add,
    qLift_support r (Finset.subset_union_left (s₂ := u.support)),
    qLift_support r (Finset.subset_union_right (s₁ := t.support))]
  have hadd (a : Q →₀ ℕ) : coeff a (t + u) = coeff a t + coeff a u :=
    (MvPolynomial.lcoeff ℤ a).map_add t u
  simp [hadd, add_mul, Finset.sum_add_distrib]

def qLiftHom (q : Q → ℂ) : MonomialWeights Q →+ MvPolynomial Q ℂ where
  toFun t := qLift r t q
  map_zero' := qLift_zero ..
  map_add' _ _ := qLift_add ..

lemma qLift_monomial (a : Q →₀ ℕ) (c : ℤ) (q) :
    qLift r (monomial a c) q = C (↑c : ℂ) *
      ∑ j ∈ Finset.range r, C (factor r j (monoEval a q)) * dot a X ^ j := by
  rw [qLift_support r support_monomial_subset]
  classical
  simp [coeff_monomial]

lemma Shape.lifts_add (s : Shape) (c d : s.Code) (ℓ) :
    s.lifts (c+d) ℓ = s.lifts c ℓ + s.lifts d ℓ := by
  funext o i; exact qLift_add ..

lemma Shape.low_lifts (s : Shape) (c : s.Code) (ℓ) :
    s.Low (s.lifts c ℓ) :=
  fun _ i => (Nat.le_sub_one_iff_lt (s.level_pos i)).mp (totalDegree_qLift ..)

end lifts

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
