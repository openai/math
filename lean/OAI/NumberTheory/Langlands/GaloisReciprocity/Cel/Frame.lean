module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Lab.Split
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mode

/-!
# Cell convolution algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


abbrev Frame (L : Lab) := Reading (fun a b => L.raw a = L.raw b)

abbrev Film (L : Lab) := Reading (Eq (α := L.H))

instance : Mill (Eq (α := L.H)) where
  μ := haarProb _
  closed _ _ _ _ h := congrArg _ h

def Film.ofSignal {f : L.H → ℂ} (h : IsSignal f) : Film L :=
  Reading.mk f h fun _ _ => congrArg _

def Film.white (L : Lab) : Film L :=
  .ofSignal (f := 1) (compactSignal continuous_const)

def Film.poly (X : UDual L.H) (A : X.Mat) : Film L :=
  .ofSignal (compactSignal (X.poly A).continuous)

@[simp] lemma Film.coe_mul (f g : Film L) :
    ⇑(f * g) = mulConv (haarProb L.H) f g := rfl

@[simp] lemma Film.coe_white : ⇑(Film.white L) = 1 := rfl

@[simp] lemma Film.coe_poly (X : UDual L.H) (A : X.Mat) :
    ⇑(Film.poly X A) = X.poly A := rfl

def Frame.white (L : Lab) : Frame L :=
  Reading.mk 1 (compactSignal continuous_const) fun _ _ _ => rfl

@[simp] lemma Frame.coe_white : ⇑(Frame.white L) = 1 := rfl

namespace Lab

lemma port_signal (f : Film L) : IsSignal (L.port f) := by
  refine IsSignal.const_smul ?_ _
  constructor
  · exact (f.measurable.sumElim measurable_const).comp L.continuous_raw.measurable
  · exact HasCompactSupport.of_compactSpace _
  · obtain ⟨C, hC, hc⟩ := f.signal.bdd_pos
    refine ⟨C, fun x => ?_⟩
    induction x using byAdmission with
    | yes => simpa using hc _
    | no x h => simpa [extend_blank _ _ h] using hC.le

end Lab

def port : Film L →ₗ[ℂ] Frame L where
  toFun f := Reading.mk (L.port f) (Lab.port_signal f)
    (fun _ _ h => by simp [Lab.port, Lab.extend, h])
  map_add' f g := by
    ext x
    induction x using Lab.byAdmission with
    | yes => simp [mul_add]
    | no x h => simp [Lab.port_blank _ h]
  map_smul' c f := by
    ext x
    induction x using Lab.byAdmission with
    | yes => simp [mul_left_comm]
    | no x h => simp [Lab.port_blank _ h]

@[simp] lemma port_coe (f : Film L) : ⇑(port f) = L.port f := rfl

lemma port_conj (f : Film L) : port (star f) = star (port f) := by
  ext x
  induction x using Lab.byAdmission with
  | yes => simp
  | no x h => simp [Lab.port_blank _ h]

lemma Frame.decomp (u : Frame L) :
    ∃ (c : ℂ) (f : Film L), u = c • white L + port f := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ x ∉ L.A, u x = c := by
    by_cases h : ∃ x, x ∉ L.A
    · obtain ⟨x, hx⟩ := h
      exact ⟨_, fun y hy => u.same ((Lab.raw_of_notMem hy).trans (Lab.raw_of_notMem hx).symm)⟩
    · exact ⟨0, fun x hx => False.elim (h ⟨x,hx⟩)⟩
  obtain ⟨s, hs, he⟩ := L.q_section
  have hf := ((u.signal.comp (measurable_subtype_coe.comp hs)
    (HasCompactSupport.of_compactSpace _)).sub
      (compactSignal (f := fun _ => c) continuous_const)).const_smul (L.r : ℂ)⁻¹
  refine ⟨c, .ofSignal hf, ?_⟩
  ext x
  induction x using Lab.byAdmission with
  | yes a =>
    have h : u (s (L.q a)) = u a := u.same (by simp [he _])
    have hr : (L.r : ℂ) ≠ 0 := by exact_mod_cast L.pos.ne'
    simp [Film.ofSignal, h, hr]
  | no x h => simp [Lab.port_blank _ h, hc x h]

private lemma fuse_white (f : Frame L) (x) :
    fuse f (Frame.white L) x = ∫ y, f y ∂haarProb L.G := by
  simp [fuse, mulConv_apply]

private lemma white_fuse (f : Frame L) (x) :
    fuse (Frame.white L) f x = ∫ y, f y ∂haarProb L.G := by
  simp [fuse, mulConv_eq_swap]

lemma Lab.inv_mul_blank (a : L.A) {x : L.G} (hx : x ∉ L.A) : (a : L.G)⁻¹ * x ∉ L.A :=
  fun h => hx (by simpa using mul_mem a.property h)

private lemma fuse_port (f g : Film L) :
    fuse (port f) (port g) = port (f * g) := by
  funext x
  rw [fuse, mulConv_apply, port_coe, port_coe,
    Lab.port_integral_mul (g := fun y => L.port g (y⁻¹ * x))]
  induction x using Lab.byAdmission with
  | yes a =>
    have hm : Measurable (fun y => f y * g (y⁻¹ * L.q a)) := by fun_prop
    rw [port_coe, Lab.port_coe, Film.coe_mul, mulConv_apply,
      ← Lab.integral_q hm.aestronglyMeasurable, ← integral_const_mul]
    congr 1; funext b
    change f (L.q b) * L.port g ↑(b⁻¹ * a) = _
    rw [Lab.port_coe, map_mul, map_inv]
    ring
  | no x hx => simp [Lab.port_blank _ hx,
      Lab.port_blank _ (Lab.inv_mul_blank _ hx)]

private lemma reduceR (u : Frame L) (c : ℂ) (v : Frame L) (x) :
    fuse u ⇑(c • Frame.white L + v) x =
      c * (∫ y, u y ∂haarProb L.G) + fuse u v x := by
  rw [fuse, Reading.coe_add, mulConv_add u.signal (Reading.signal _) v.signal,
    Reading.coe_smul, mulConv_smul, ← fuse_white u x]
  rfl

private lemma reduceL (c : ℂ) (u v : Frame L) (x) :
    fuse ⇑(c • Frame.white L + u) v x =
      c * (∫ y, v y ∂haarProb L.G) + fuse u v x := by
  rw [fuse, Reading.coe_add, add_mulConv (Reading.signal _) u.signal v.signal,
    Reading.coe_smul, smul_mulConv, ← white_fuse v x]
  rfl

instance : Mill (fun a b => L.raw a = L.raw b) where
  μ := haarProb _
  closed u v x y h := by
    obtain ⟨c,f,rfl⟩ := Frame.decomp u
    obtain ⟨d,g,rfl⟩ := Frame.decomp v
    change fuse _ _ x = fuse _ _ y
    rw [reduceR, reduceR, reduceL, reduceL, fuse_port,
      (port (f*g)).same h]

open Reading

lemma Frame.coe_mul (f g : Frame L) : ⇑(f * g) = fuse f g := rfl

lemma Frame.mul_white (u : Frame L) : u * white L = mean u • white L := by
  ext x
  rw [Frame.coe_mul, fuse_white]
  simp [mean]
  rfl

lemma Frame.white_mul (u : Frame L) : white L * u = mean u • white L := by
  ext x
  rw [Frame.coe_mul, white_fuse]
  simp [mean]
  rfl

@[simp] lemma port_mul (f g : Film L) : port (f * g) = port f * port g :=
  DFunLike.coe_injective (fuse_port ..).symm

lemma Frame.mean_def (f : Frame L) : mean f = ∫ x, f x ∂haarProb L.G := rfl
lemma Film.mean_def (f : Film L) : mean f = ∫ x, f x ∂haarProb L.H := rfl

@[simp] lemma mean_port (f : Film L) : mean (port f) = mean f :=
  Lab.integral_port f.measurable

lemma Film.white_mul (f : Film L) : white L * f = mean f • white L := by
  ext x
  simp [mulConv_eq_swap, Film.mean_def]

lemma Film.mul_white (f : Film L) : f * white L = mean f • white L := by
  ext x
  simp [mulConv_apply, Film.mean_def]

@[simp] lemma Frame.mean_white : mean (Frame.white L) = 1 := by simp [Frame.mean_def]
@[simp] lemma Film.mean_white : mean (Film.white L) = 1 := by simp [Film.mean_def]

@[simp] lemma Frame.star_white : star (Frame.white L) = Frame.white L := by ext; simp
@[simp] lemma Film.star_white : star (Film.white L) = Film.white L := by ext; simp

lemma Frame.continuous_white : Continuous (Frame.white L) := continuous_const
lemma continuous_port (f : Film L) (h : Continuous f) : Continuous (port f) :=
  (L.continuous_extend 0 h).const_smul _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
