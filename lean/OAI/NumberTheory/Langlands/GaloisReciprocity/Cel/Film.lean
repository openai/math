module

public import OAI.NumberTheory.Langlands.URep.URepBasic
public import OAI.NumberTheory.Langlands.UDual.Schur
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Frame
public import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.FourierConv

/-!
# Slots in the label convolution algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


namespace Film

open Analysis.Langlands

@[simp] lemma one_poly : poly (L := L) 1 1 = white L := by
  ext x; simp [UDual.poly_one_apply]

variable (X : UDual L.H) (f : Film L)

lemma mul_poly : f * poly X 1 = poly X (X.fourier f) := by
  ext x
  rw [Film.coe_mul, mulConv_apply]
  change _ = X.proj f x
  rw [X.proj_apply f.signal.integrable, ← integral_const_mul]
  simp [UDual.poly_one_apply, mul_left_comm]

lemma poly_comm : poly X 1 * f = f * poly X 1 := by
  ext x
  rw [Film.coe_mul, mulConv_eq_swap, Film.coe_mul, mulConv_apply]
  congr 1; funext y
  simp only [Film.coe_poly, UDual.poly_one_apply]
  rw [show X.char (x * y⁻¹) = _ from X.urep.char_mul_comm ..]
  ring

@[simp] lemma poly_zero : poly X 0 = 0 := by ext; simp [UDual.poly_zero]

lemma absorb (A) : poly X A * poly X 1 = poly X A := by
  rw [mul_poly, coe_poly, X.fourier_poly]

lemma kill {Y} (h : Y ≠ X) (A) : poly X A * poly Y 1 = 0 := by
  rw [mul_poly, coe_poly, Y.fourier_poly_ne h, poly_zero]

lemma mean_poly (h : X ≠ 1) (A) : mean (poly X A) = 0 := by
  simpa [mean_mul] using congrArg Reading.mean (kill X h.symm A)

lemma poly_mul_poly (A B) : poly X A * poly X B = poly X (B * A) := by
  conv => lhs; rhs; rw [← absorb X B]
  rw [← mul_assoc, mul_poly, Film.coe_mul, X.fourier_mulConv
    (Reading.signal _).integrable (Reading.signal _).integrable]
  simp [UDual.fourier_poly]

end Film

namespace Frame

def blank (L : Lab) : Frame L := port (Film.white L) - white L

@[simp] lemma coe_blank : ⇑(blank L) = L.contrast := by
  funext x
  induction x using Lab.byAdmission with
  | yes => simp [blank, Lab.contrast]
  | no x h => simp [blank, Lab.port_blank _ h, Lab.contrast, Lab.extend_blank _ _ h]

@[simp] lemma mean_blank : mean (blank L) = 0 := by simp [blank]

lemma port_mul_blank (f : Film L) : port f * blank L = mean f • blank L := by
  simp only [blank, mul_sub, ← port_mul, Film.mul_white, map_smul, mul_white, mean_port, smul_sub]

lemma blank_mul_port (f : Film L) : blank L * port f = mean f • blank L := by
  simp only [blank, sub_mul, ← port_mul, Film.white_mul, map_smul, white_mul, mean_port, smul_sub]

lemma blank_mul_blank : blank L * blank L = blank L := by
  nth_rw 1 [blank]
  simp [sub_mul, port_mul_blank, white_mul]

@[simp] lemma star_blank : star (blank L) = blank L := by simp [blank, ← port_conj]

lemma blank_zero (h : L.r = 1) : blank L = 0 := by
  ext x
  rw [coe_blank, Reading.coe_zero]
  simp [Lab.contrast, Lab.extend, Lab.raw, L.admit_all h, h]

end Frame

namespace Mode

def e : Mode L → Frame L
  | scalar => Frame.white L
  | blank _ => Frame.blank L
  | wave X _ => port (Film.poly X 1)

variable (i : Mode L)

lemma coe_e : ⇑i.e = i.unit := by
  cases i with
  | scalar | wave => rfl
  | blank => exact Frame.coe_blank

@[simp] lemma square : i.e * i.e = i.e := by
  cases i <;> simp [e, Frame.white_mul, Frame.blank_mul_blank,
    ← port_mul, Film.absorb]

lemma comm (u : Frame L) : i.e * u = u * i.e := by
  obtain ⟨c,f,rfl⟩ := Frame.decomp u
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Frame.white_mul, Frame.mul_white]
  congr 1
  cases i <;> simp [e, Frame.white_mul, Frame.mul_white,
    Frame.blank_mul_port, Frame.port_mul_blank, ← port_mul, Film.poly_comm]

lemma mean_e : mean i.e = i.offset := by
  cases i with
  | scalar | blank => simp [e, offset]
  | wave X h => simp [e, offset, Film.mean_poly X h]

lemma mean_zero (h : i ≠ scalar) : mean i.e = 0 := by
  rw [mean_e]
  cases i <;> simp_all [offset]

lemma kill {j : Mode L} (h : i ≠ j) : i.e * j.e = 0 := by
  by_cases hi : i = scalar
  · subst i
    rw [e, Frame.white_mul, j.mean_zero (Ne.symm h), zero_smul]
  by_cases hj : j = scalar
  · subst j
    rw [show Mode.scalar.e = Frame.white L from rfl, Frame.mul_white, i.mean_zero hi, zero_smul]
  cases i <;> cases j <;> try contradiction
  · rename_i X hX; simp [e, Frame.blank_mul_port, Film.mean_poly X hX]
  · rename_i X hX _
    simp [e, Frame.port_mul_blank, Film.mean_poly X hX]
  · rename_i X _ Y _
    have : Y ≠ X := by rintro rfl; exact h rfl
    simp [e, ← port_mul, Film.kill X this]

def facet : Frame L →ₗ[ℂ] Frame L where
  toFun f := f * i.e
  map_add' _ _ := add_mul ..
  map_smul' _ _ := smul_mul_assoc ..

lemma coe_facet (u : Frame L) : ⇑(i.facet u) = i.proj u := by
  rw [proj, ← coe_e]
  rfl

lemma facet_def (u : Frame L) : i.facet u = u * i.e := rfl

lemma facet_mul (u v : Frame L) : i.facet (u*v) = i.facet u * i.facet v := by
  simp only [facet_def, mul_assoc]
  rw [← mul_assoc i.e, i.comm, mul_assoc, square]

lemma facet_left (u v : Frame L) : i.facet (u*v) = i.facet u * v := by
  simp only [facet_def, mul_assoc]
  rw [i.comm]

lemma facet_right (u v : Frame L) : i.facet (u*v) = u * i.facet v := mul_assoc ..

@[simp] lemma idem (u : Frame L) : i.facet (i.facet u) = i.facet u := by
  simp [facet_def, mul_assoc]

lemma facet_ne {j : Mode L} (h : i ≠ j) (u) : i.facet (j.facet u) = 0 := by
  simp [facet_def, mul_assoc, j.kill h.symm]

lemma slot_ex {f} (h : i.Slot f) : ∃ u : Frame L, i.facet u = u ∧ ⇑u = f := by
  cases i with
  | scalar =>
    obtain ⟨c, rfl⟩ := h
    refine ⟨c • Frame.white L, ?_, ?_⟩
    · simp [facet_def, e, Frame.mul_white]
    · ext; simp
  | blank =>
    obtain ⟨c, rfl⟩ := h
    refine ⟨c • Frame.blank L, ?_, ?_⟩
    · simp [facet_def, e, Frame.blank_mul_blank]
    · simp
  | wave X hX =>
    obtain ⟨A, rfl⟩ := h
    exact ⟨port (Film.poly X A), by simp [facet_def,e,← port_mul, Film.absorb], rfl⟩

lemma slot_facet (u : Frame L) : i.Slot (i.facet u) := by
  by_cases hi : i = scalar
  · subst i
    rw [facet_def, e, Frame.mul_white]
    exact ⟨mean u, by ext; simp⟩
  obtain ⟨c,f,rfl⟩ := Frame.decomp u
  rw [facet_def,add_mul,smul_mul_assoc, Frame.white_mul,i.mean_zero hi, zero_smul,smul_zero,zero_add]
  cases i with
  | scalar => contradiction
  | blank =>
    rw [e, Frame.port_mul_blank]
    exact ⟨mean f, by simp⟩
  | wave X _ =>
    rw [e, ← port_mul, Film.mul_poly]
    exact ⟨_, rfl⟩

lemma slot_iff (u : Frame L) : i.Slot u ↔ i.facet u = u := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := i.slot_ex h
    simpa only [DFunLike.coe_injective he] using hv
  · intro h
    simpa only [h] using i.slot_facet u

lemma Slot.continuous {i : Mode L} {f} (h : i.Slot f) : Continuous f := by
  cases i with
  | scalar => obtain ⟨c,rfl⟩ := h; exact continuous_const
  | blank =>
    obtain ⟨c,rfl⟩ := h; exact (L.continuous_extend _ continuous_const).const_smul _
  | wave X _ =>
    obtain ⟨A,rfl⟩ := h
    exact (L.continuous_extend _ (X.poly A).continuous).const_smul _

lemma continuous_facet (u : Frame L) : Continuous (i.facet u) := (i.slot_facet u).continuous

@[simp] lemma facet_e : i.facet i.e = i.e := i.square

lemma continuous_e : Continuous i.e := by simpa using i.continuous_facet i.e

lemma hermitian (x : L.G) : i.e x⁻¹ = conj (i.e x) := by
  cases i with
  | scalar => simp [e]
  | blank =>
    simp [e, Lab.contrast, Lab.extend, Lab.raw]
    split <;> simp
  | wave X _ =>
    induction x using Lab.byAdmission with
    | yes a =>
      rw [← show ↑(a⁻¹) = (a : L.G)⁻¹ from rfl]
      simp only [e, port_coe, Lab.port_coe, Film.coe_poly, UDual.poly_one_apply, map_inv]
      rw [show X.char _ = _ from X.urep.char_inv _]
      simp
    | no x h => simp [e, Lab.port_blank, h]

def peak : Mode L → ℝ
  | scalar => 1
  | blank _ => L.r - 1
  | wave X _ => L.r * (X.dim * X.dim)

lemma peak_pos : 0 < i.peak := by
  cases i with
  | scalar => exact zero_lt_one
  | blank h => exact sub_pos.mpr h
  | wave X _ =>
    simp only [peak]
    have := L.pos; have := X.dim_pos; positivity

@[simp] lemma e_one : i.e 1 = i.peak := by
  change i.e ↑(1 : L.A) = _
  cases i with
  | scalar => simp [e, peak]
  | blank => simp only [e, Frame.coe_blank, Lab.contrast, Lab.extend_coe, peak]; push_cast; rfl
  | wave X _ =>
    simp only [e, port_coe,Lab.port_coe, Film.coe_poly, UDual.poly_one_apply, map_one, peak]
    rw [show X.char _ = _ from X.urep.char_one]
    push_cast; rfl

lemma e_ne_zero : i.e ≠ 0 := fun h => by
  have := i.e_one; rw [h] at this
  exact i.peak_pos.ne' (by simpa using this.symm)

lemma norm_e (x : L.G) : ‖i.e x‖ ≤ i.peak := by
  cases i with
  | scalar => simp [e, peak]
  | blank h =>
    induction x using Lab.byAdmission with
    | yes a =>
      simp [e,Lab.contrast,peak,← Complex.ofReal_one,← Complex.ofReal_sub,
        abs_of_pos (sub_pos.mpr h)]
    | no x hx =>
      simpa [e, Lab.contrast,Lab.extend_blank _ _ hx,peak] using (show 1 ≤ L.r - 1 by
        linarith [L.two_le h])
  | wave X _ =>
    induction x using Lab.byAdmission with
    | yes a =>
      simp [e,peak,UDual.poly_one_apply,abs_of_pos L.pos]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (X.urep.norm_char_le _) (by positivity)) L.pos.le
    | no x hx =>
      simp [e, Lab.port_blank _ hx,peak]
      have := L.pos; positivity

end Mode

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
