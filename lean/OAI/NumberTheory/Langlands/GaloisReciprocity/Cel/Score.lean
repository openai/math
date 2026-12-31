module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Hilbert
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Size

/-!
# Cell signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


abbrev Beat := Multiplicative ℝ
abbrev Score (L : Lab) :=
  Reading (fun p q : TimeGroup L.G => p.1 = q.1 ∧ L.raw p.2 = L.raw q.2)

namespace Score

open Analysis.Langlands MeasureTheory.Langlands

def slice (x : Beat) : Score L →ₗ[ℂ] Frame L where
  toFun F := Reading.mk (fun a => F (x,a))
    (F.signal.comp (measurable_const.prodMk measurable_id)
      (HasCompactSupport.of_compactSpace _))
    fun _ _ h => F.same ⟨rfl,h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (F G : Score L)

lemma slice_apply (x a) : slice x F a = F (x,a) := rfl

lemma slice_ext (h : ∀ x, slice x F = slice x G) : F = G :=
  DFunLike.ext _ _ (fun (x,a) => DFunLike.congr_fun (h x) a)

private lemma seat (x a) :
    mulConv (kappa L.G) F G (x,a) =
      ∫ y, (slice y F * slice (y⁻¹ * x) G) a :=
  integral_prod _ (F.signal.integrable_mulConv G.signal _ (μ := kappa L.G))

instance : Mill (fun p q : TimeGroup L.G => p.1 = q.1 ∧ L.raw p.2 = L.raw q.2) where
  μ := kappa L.G
  closed F G := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨h,h'⟩
    change x = y at h
    subst y
    rw [seat,seat]
    congr 1; funext t
    exact Reading.same _ h'

lemma coe_mul : ⇑(F * G) = mulConv (kappa L.G) F G := rfl

lemma slice_mul (x a) :
    slice x (F * G) a = ∫ y, (slice y F * slice (y⁻¹*x) G) a :=
  seat ..

lemma line_int (a) : Integrable (fun x => F (x,a)) volume :=
  (line F.signal measurable_const).integrable

def total : Score L →ₗ[ℂ] Frame L where
  toFun F := Reading.mk (fun a => ∫ x, F (x,a))
    (integrate (turned F.signal) volume)
    (fun a b h => by simp_rw [show ∀ x, F (x,a) = F (x,b) from fun _ => F.same ⟨rfl,h⟩])
  map_add' F G := DFunLike.ext _ _ (fun a => integral_add (line_int F a) (line_int G a))
  map_smul' c F := DFunLike.ext _ _ (fun a => integral_smul c (fun x => F (x,a)))

lemma total_apply (a) : total F a = ∫ x, F (x,a) := rfl

lemma mean_total : mean (total F) = mean F :=
  (integral_prod_symm _ F.signal.integrable).symm

open scoped Pointwise in
private lemma cross (a) :
    Integrable (fun p : Beat × TimeGroup L.G => F p.2 * G (p.2⁻¹ * (p.1,a)))
      (volume.prod (kappa L.G)) := by
  apply IsSignal.integrable
  refine ⟨by fun_prop, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (((F.signal.hasCompactSupport.mul G.signal.hasCompactSupport).image continuous_fst).prod
        F.signal.hasCompactSupport) ?_
    intro p h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp h
    exact ⟨⟨(p.1,a), ⟨_,subset_tsupport _ h1,_,subset_tsupport _ h2,
      mul_inv_cancel_left _ _⟩,rfl⟩,subset_tsupport _ h1⟩
  · obtain ⟨c,hc,h⟩ := F.signal.bdd_pos
    obtain ⟨d,k⟩ := G.signal.bdd
    exact ⟨c*d, fun p => by rw [norm_mul]; exact mul_le_mul (h _) (k _) (norm_nonneg _) hc.le⟩

lemma total_mul : total (F * G) = total F * total G := by
  ext a
  simp only [total_apply, coe_mul,mulConv_apply]
  have h := cross F G a
  rw [integral_integral_swap h]
  have h' := h.integral_prod_right
  unfold kappa at h' ⊢
  rw [integral_prod_symm _ h',
    Frame.coe_mul, fuse, mulConv_apply]
  change (∫ b, ∫ y, ∫ x, F (y,b) * G (y⁻¹*x,b⁻¹*a) ∂volume ∂volume ∂haarProb L.G) = _
  congr 1; funext b
  simp_rw [integral_const_mul, integral_mul_left_eq_self (fun x => G (x,b⁻¹*a)),
    integral_mul_const]
  rfl

open Complex (exp I)

def twist (z : ℂ) : Score L →ₗ[ℂ] Score L where
  toFun F := Reading.mk (fun p => exp (z * p.1.toAdd) * F p)
    (F.signal.continuous_mul (g := fun p => exp (z * p.1.toAdd)) (by fun_prop))
    fun _ _ h => by rw [h.1,F.same h]
  map_add' _ _ := DFunLike.ext _ _ (fun _ => mul_add ..)
  map_smul' _ _ := DFunLike.ext _ _ (fun _ => mul_left_comm ..)

lemma twist_apply (z p) : twist z F p = exp (z * p.1.toAdd) * F p := rfl

lemma slice_twist (z x) : slice x (twist z F) = exp (z*x.toAdd) • slice x F := rfl

lemma twist_mul (z) : twist z (F * G) = twist z F * twist z G := by
  ext p
  simp only [twist_apply, coe_mul,mulConv_apply]
  rw [← integral_const_mul]
  congr 1; funext q
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  simp [← mul_add]

def hatAt (t : ℝ) : Score L →ₗ[ℂ] Frame L :=
  total.comp (twist (I*t))

lemma hatAt_coe (t : ℝ) : ⇑(hatAt t F) = hat F t := rfl

lemma hatAt_mul (t : ℝ) : hatAt t (F * G) = hatAt t F * hatAt t G := by
  simp [hatAt,twist_mul,total_mul]

lemma total_star : total (star F) = star (total F) := by
  ext a; exact integral_conj

lemma twist_star (z) : twist z (star F) = star (twist (conj z) F) := by
  ext p; simp [← Complex.exp_conj, twist_apply]

lemma hatAt_star (t) : hatAt t (star F) = star (hatAt (-t) F) := by
  simp [hatAt,twist_star,total_star]

def rev : Score L :=
  Reading.mk (fun p => conj (F p⁻¹))
    ((star F).signal.comp_homeomorph (Homeomorph.inv _))
    fun _ _ h => congrArg _ (F.same ⟨congrArg Inv.inv h.1, Lab.raw_inv h.2⟩)

lemma rev_apply (p) : rev F p = conj (F p⁻¹) := rfl

lemma total_rev : total (rev F) = Frame.rev (total F) := by
  ext a
  rw [total_apply,Frame.rev_apply,total_apply,← integral_conj]
  exact integral_inv_eq_self (fun x => conj (F (x,a⁻¹))) volume

lemma twist_rev (z) : twist z (rev F) = rev (twist (-conj z) F) := by
  ext p; simp [← Complex.exp_conj, twist_apply,rev_apply]

lemma hatAt_rev (t) : hatAt t (rev F) = Frame.rev (hatAt t F) := by
  simp [hatAt,twist_rev,total_rev]

def jump (s : ℝ) : TimeGroup L.G := (ofAdd s, 1)

lemma jump_comm (s) (p : TimeGroup L.G) : jump s * p = p * jump s := by
  ext <;> simp [jump,mul_comm (ofAdd s)]

def shift (s : ℝ) : Score L →ₗ[ℂ] Score L where
  toFun F := Reading.mk (fun p => F (jump (-s) * p))
    (F.signal.comp_homeomorph (Homeomorph.mulLeft _))
    fun p q h => F.same ⟨congrArg (ofAdd (-s) * ·) h.1, by simpa [jump] using h.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_apply (s p) : shift s F p = F (jump (-s) * p) := rfl

lemma slice_shift (s x) : slice x (shift s F) = slice (ofAdd (-s) * x) F := by
  ext; simp [slice_apply,shift_apply,jump]

@[simp] lemma shift_zero : shift 0 F = F := by ext; simp [shift_apply,jump,← Prod.one_eq_mk]

lemma shift_shift (s t) : shift s (shift t F) = shift (s+t) F := by
  ext; simp [shift_apply,jump, ← mul_assoc]

lemma shift_mul (s) : shift s F * G = shift s (F * G) :=
  DFunLike.ext _ _ (fun p => (mulConv_mul_left (μ := kappa L.G) F G (jump (-s)) p).symm)

lemma mul_shift (s) : F * shift s G = shift s (F * G) := by
  ext p
  simp only [shift_apply, coe_mul,mulConv_apply,← mul_assoc]
  congr 1; funext x
  rw [jump_comm]

lemma total_shift (s) : total (shift s F) = total F := by
  ext a
  simp only [total_apply, shift_apply,jump,Prod.mk_mul_mk,one_mul]
  exact integral_mul_left_eq_self (fun x => F (x,a)) _

lemma twist_shift (z s) : twist z (shift s F) = exp (z*s) • shift s (twist z F) := by
  ext p
  simp only [twist_apply, shift_apply, coe_smul, Pi.smul_apply,smul_eq_mul, ← mul_assoc,
    ← Complex.exp_add, ← mul_add]
  simp [jump]

lemma hatAt_shift (t s : ℝ) :
    hatAt t (shift s F) = exp (I*t*s) • hatAt t F := by simp [hatAt,twist_shift,total_shift]

end Score

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
