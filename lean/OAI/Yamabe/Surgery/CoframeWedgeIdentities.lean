module

public import OAI.Yamabe.Surgery.CoframeWedgePoint
public import OAI.Yamabe.Manifolds.Alternating.ScalarWedge

namespace OAI

/-! # Complex wedge products

The generic wedges are bilinear over ℝ; here we collect the
additional complex-linear properties and formulas for real
and imaginary parts.
-/

public section
noncomputable section
namespace Yamabe.Surgery

open Manifolds

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l m n : ℕ}

section
variable (e e' : Alternating E ℂ m) (f f' : Alternating E ℂ n)
local notation "M" => ContinuousLinearMap.mul ℝ ℂ

@[simp] theorem complexWedge_zero_left : (0 : Alternating E ℂ m) ⋏ᵢ f = 0 := Alternating.wedge_zero_left M f

@[simp] theorem complexWedge_zero_right : e ⋏ᵢ (0 : Alternating E ℂ n) = 0 := Alternating.wedge_zero_right M e

theorem complexWedge_add_left : (e + e') ⋏ᵢ f = e ⋏ᵢ f + e' ⋏ᵢ f :=
    Alternating.wedge_add_left M e e' f

theorem complexWedge_add_right : e ⋏ᵢ (f + f') = e ⋏ᵢ f + e ⋏ᵢ f' :=
    Alternating.wedge_add_right M e f f'

theorem complexWedge_neg_left : (-e) ⋏ᵢ f = -(e ⋏ᵢ f) := Alternating.wedge_neg_left M e f

theorem complexWedge_neg_right : e ⋏ᵢ (-f) = -(e ⋏ᵢ f) := Alternating.wedge_neg_right M e f

theorem complexWedge_sub_left : (e - e') ⋏ᵢ f = e ⋏ᵢ f - e' ⋏ᵢ f :=
  Alternating.wedge_sub_left M e e' f

theorem complexWedge_sub_right : e ⋏ᵢ (f - f') = e ⋏ᵢ f - e ⋏ᵢ f' :=
  Alternating.wedge_sub_right M e f f'

theorem complexWedge_comm :
    e ⋏ᵢ f = (-1 : ℝ) ^ (m*n) • Alternating.castDegree (add_comm n m) (f ⋏ᵢ e) := by
  have hc : (M).flip = M := by
    ext x y : 2
    exact mul_comm y x
  simpa only [complexWedge, hc] using Alternating.wedge_comm M e f

theorem complexWedge_assoc (d : Alternating E ℂ l) (e : Alternating E ℂ m) (f : Alternating E ℂ n) :
    (d ⋏ᵢ e) ⋏ᵢ f = Alternating.castDegree (add_assoc l m n).symm (d ⋏ᵢ (e ⋏ᵢ f)) :=
  Alternating.wedge_assoc M M M M mul_assoc d e f

theorem complexWedge_smul_real_left (x : ℝ) (e : Alternating E ℂ m) (f : Alternating E ℂ n) :
    (x • e) ⋏ᵢ f = x • (e ⋏ᵢ f) :=
  Alternating.wedge_smul_left M x e f

theorem complexWedge_smul_real_right (e : Alternating E ℂ m) (x : ℝ) (f : Alternating E ℂ n) :
    e ⋏ᵢ (x • f) = x • (e ⋏ᵢ f) :=
  Alternating.wedge_smul_right M e x f

theorem complexWedge_smul_left (c : ℂ) (e : Alternating E ℂ m) (f : Alternating E ℂ n) :
    (c • e) ⋏ᵢ f = c • (e ⋏ᵢ f) :=
  (Alternating.map_wedge_map (M c) M M (M c) 1 (fun x y => (mul_assoc c x y).symm) e f).symm

theorem complexWedge_smul_right (e : Alternating E ℂ m) (c : ℂ) (f : Alternating E ℂ n) :
    e ⋏ᵢ (c • f) = c • (e ⋏ᵢ f) :=
  (Alternating.map_wedge_map (M c) M M 1 (M c) (fun x y => mul_left_comm c x y) e f).symm

theorem complexWedge_complex_left (a : Alternating E ℝ m) (f : Alternating E ℂ n) :
    complex a ⋏ᵢ f = a ⋏ᵣ f :=
  Alternating.wedge_map_left M Complex.ofRealCLM (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun _ _ => Complex.real_smul.symm) a f

theorem pull_complexWedge (L : F →L[ℝ] E) (e : Alternating E ℂ m) (f : Alternating E ℂ n) :
    Alternating.pull L (e ⋏ᵢ f) = (e.pull L) ⋏ᵢ (f.pull L) :=
  Alternating.pull_wedge L M e f

theorem complexWedge_one_one (e f : Alternating E ℂ 1) (v : Fin 2 → E) :
    (e ⋏ᵢ f) v =
      e.to1 (v 0) * f.to1 (v 1) - e.to1 (v 1) * f.to1 (v 0) :=
  Alternating.wedge_one_one M e f v

end

theorem complex_swedge (a : Alternating E ℝ m) (b : Alternating E ℝ n) :
    complex (a ⋏ᵣ b) = complex a ⋏ᵢ complex b := by
  rw [complexWedge_complex_left]
  exact Alternating.map_scalarWedge Complex.ofRealCLM a b

theorem swedge_smul_complex (a : Alternating E ℝ m) (c : ℂ) (f : Alternating E ℂ n) :
    a ⋏ᵣ (c • f) = c • (a ⋏ᵣ f) := by
  simp only [← complexWedge_complex_left, complexWedge_smul_right]

variable (a : Alternating E ℝ m) (e : Alternating E ℂ m) (f : Alternating E ℂ n)

theorem rePart_swedge : rePart (a ⋏ᵣ f) = a ⋏ᵣ rePart f :=
  Alternating.map_scalarWedge Complex.reCLM a f

theorem imPart_swedge : imPart (a ⋏ᵣ f) = a ⋏ᵣ imPart f :=
  Alternating.map_scalarWedge Complex.imCLM a f

theorem conjPart_swedge : conjPart (a ⋏ᵣ f) = a ⋏ᵣ conjPart f :=
  Alternating.map_scalarWedge (Complex.conjCLE : ℂ →L[ℝ] ℂ) a f

theorem complexWedge_decomp_left :
    e ⋏ᵢ f = rePart e ⋏ᵣ f + Complex.I • (imPart e ⋏ᵣ f) := by
  rw [← complexWedge_complex_left, ← complexWedge_complex_left,
    ← complexWedge_smul_left, ← complexWedge_add_left, ← complexPair, complexPair_parts]

theorem rePart_complexWedge :
    rePart (e ⋏ᵢ f) = rePart e ⋏ᵣ rePart f - imPart e ⋏ᵣ imPart f := by
  simp [complexWedge_decomp_left, rePart_add, rePart_smul, rePart_swedge, imPart_swedge,
    sub_eq_add_neg]

theorem imPart_complexWedge :
    imPart (e ⋏ᵢ f) = rePart e ⋏ᵣ imPart f + imPart e ⋏ᵣ rePart f := by
  simp [complexWedge_decomp_left, imPart_add, imPart_smul, rePart_swedge, imPart_swedge]

theorem conjPart_complexWedge :
    conjPart (e ⋏ᵢ f) = conjPart e ⋏ᵢ conjPart f := by
  apply complex_ext
  · simp [rePart_complexWedge]
  · simp [imPart_complexWedge, add_comm]

theorem rePart_redeg (h : m = n) :
    rePart (Alternating.castDegree h e) = Alternating.castDegree h (rePart e) := by subst h; rfl

theorem imPart_redeg (h : m = n) :
    imPart (Alternating.castDegree h e) = Alternating.castDegree h (imPart e) := by subst h; rfl

theorem rePart_of0 (c : ℂ) :
    rePart (Alternating.of0 (E := E) c) = Alternating.of0 c.re := rfl

theorem imPart_of0 (c : ℂ) :
    imPart (Alternating.of0 (E := E) c) = Alternating.of0 c.im := rfl

end Yamabe.Surgery

end

end

end OAI
