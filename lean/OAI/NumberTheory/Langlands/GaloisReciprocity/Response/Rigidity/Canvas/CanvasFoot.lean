module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity.Canvas.RealSlice
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.FootMap.Foot

/-!
# Affine foot rigidity after auxiliary translation
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

namespace Canvas

open Fwd.E

variable {ι : Type} [Fintype ι]
    {M : Type} [NormedAddCommGroup M]
    {Y : Type} [MetricSpace Y] [Zero Y] {D : Canvas ι M Y}

structure Raw (D : Canvas ι M Y) : Prop where
  trans : D.Expands (fun _ => True)
  norm (v : M) {x} (hx : x ≠ 0) : pairing (D.T v x) (D.T v x) = 1
  orthogonal {v : M} (hv : ‖v‖ = 1) {x y} (hxy : LinearIndependent ℂ ![x,y])
    (h : 1 + ⟪x, y⟫_ℂ = 0) : pairing (D.T v x) (D.T v y) = 0
  foot {v : M} (hv : ‖v‖ = 1) {c x} (hc : c ≠ 0) (h : ⟪c, x⟫_ℂ = ⟪c, c⟫_ℂ) :
    (1 + ‖c‖ ^ 2) / (1 + ‖x‖ ^ 2) ≤ pairing (D.T v c) (D.T v x)
  pure {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    pairing (D.T 0 x) (D.T 0 y) = ‖⟪x, y⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2)

private def Z (D : Canvas ι M Y) (v : M) (x : Vec ι) : Y :=
  D.shift (1 + ‖x‖ ^ 2) v x 1 x

variable {v : M} {c x y : Vec ι}

private lemma Z_pair (h : D.Raw) (hv : ‖v‖ = 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    pairing (Z D v x) (Z D v y) =
      (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) * pairing (D.T v x) (D.T v y) - ‖⟪x, y⟫_ℂ‖ ^ 2 := by
  rw [Z, Z, h.trans.expand (by positivity) (by positivity) zero_le_one zero_le_one hx hy
    trivial trivial, h.trans.mixed _ hx trivial, h.trans.mixed _ hy trivial, h.trans.neg trivial
    trivial, hv, one_pow, norm_inner_symm y x]
  field_simp
  ring

lemma foot_ne (hc : c ≠ 0) (hx : ⟪c, x⟫_ℂ = ⟪c, c⟫_ℂ) : x ≠ 0 := by
  rintro rfl
  rw [inner_zero_right] at hx
  exact hc (inner_self_eq_zero.mp hx.symm)

private lemma foot_ind (hc : c ≠ 0) (hx : ⟪c, x⟫_ℂ = ⟪c, c⟫_ℂ) (hy : ⟪c, y⟫_ℂ = ⟪c, c⟫_ℂ)
    (hxy : ⟪x, y⟫_ℂ = -1) : LinearIndependent ℂ ![x,y] := by
  refine linearIndependent_fin2.mpr ⟨foot_ne hc hy, ?_⟩
  change ∀ a : ℂ, a • y ≠ x
  rintro a rfl
  rw [inner_smul_right, hy] at hx
  have ha : a = 1 := mul_right_cancel₀ (mt inner_self_eq_zero.mp hc) (hx.trans (one_mul _).symm)
  rw [ha, one_smul, inner_self] at hxy
  have : ‖y‖ ^ 2 = -1 := by exact_mod_cast hxy
  nlinarith

private lemma on_slice (h : D.Raw) (hv : ‖v‖ = 1) (W : Submodule ℝ (Vec ι))
    (hW : ∀ a b : W, ⟪(a : Vec ι), (b : Vec ι)⟫_ℂ = (⟪a, b⟫_ℝ : ℂ)) :
    FootMap (fun x : W => Z D v x) := by
  have ne {x : W} (hx : x ≠ 0) : (x : Vec ι) ≠ 0 := fun he => hx (Subtype.ext he)
  have hr {c x : W} (h : ⟪c, x⟫_ℝ = ⟪c, c⟫_ℝ) :
      ⟪(c : Vec ι), (x : Vec ι)⟫_ℂ = ⟪(c : Vec ι), (c : Vec ι)⟫_ℂ := by rw [hW, hW, h]
  constructor
  · intro x hx
    rw [Z_pair h hv (ne hx) (ne hx), h.norm v (ne hx), inner_self, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), real_inner_self_eq_norm_sq]
    change (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) * 1 - (‖x‖ ^ 2) ^ 2 = _
    ring
  · intro c x hc hx
    have hf := (div_le_iff₀ (by positivity : 0 < 1 + ‖(x : Vec ι)‖ ^ 2)).mp
      (h.foot hv (ne hc) (hr hx))
    rw [Z_pair h hv (ne hc) (foot_ne (ne hc) (hr hx)), hx, real_inner_self_eq_norm_sq, hr hx,
      inner_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    change 1 + 2 * ‖(c : Vec ι)‖ ^ 2 ≤ _
    linear_combination (1 + ‖(c : Vec ι)‖ ^ 2) * hf
  · intro c x y hc hx hy hxy
    have hoog : ⟪(x : Vec ι), (y : Vec ι)⟫_ℂ = -1 := by rw [hW, hxy]; simp
    rw [Z_pair h hv (foot_ne (ne hc) (hr hx)) (foot_ne (ne hc) (hr hy)),
      h.orthogonal hv (foot_ind (ne hc) (hr hx) (hr hy) hoog) (by rw [hoog, add_neg_cancel]),
      hoog, hxy]
    norm_num

variable [CAT0Cone Y]

private lemma gram_unit (h : D.Raw) (hdim : 4 ≤ Fintype.card ι) (hv : ‖v‖ = 1)
    (hx : x ≠ 0) (hy : y ≠ 0) {d : ℝ} (hd : ⟪x, y⟫_ℂ = d) :
    pairing (D.T v x) (D.T v y) * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) = (1 + d) ^ 2 := by
  obtain ⟨W, hx', hy', hw, hi⟩ := real_slice hdim (x := x) (y := y) (by rw [hd]; rfl)
  let a : W := ⟨x,hx'⟩
  let b : W := ⟨y,hy'⟩
  have e : ⟪a, b⟫_ℝ = d := Complex.ofReal_injective ((hi a b).symm.trans hd)
  have hz := (on_slice h hv W hi).pairing_eq (a := a) (b := b) hw
    (fun he => hx (congrArg Subtype.val he)) (fun he => hy (congrArg Subtype.val he))
  change pairing (Z D v x) (Z D v y) = _ at hz
  rw [Z_pair h hv hx hy, hd, Complex.norm_real, Real.norm_eq_abs, sq_abs, e] at hz
  linear_combination hz

variable [InnerProductSpace ℂ M]

def Projective (D : Canvas ι M Y) : Prop :=
  ∀ (v : M) {x : Vec ι}, x ≠ 0 → ∀ {a : ℂ}, a ≠ 0 → D.T (a • v) (a • x) = D.T v x

lemma regular (h : D.Raw) (hdim : 4 ≤ Fintype.card ι) (hp : D.Projective) :
    D.Regular where
  trans := h.trans.restrict
  gram v x y hx hy d hd := by
    by_cases hv : v = 0
    · subst v
      rw [h.pure hx hy, hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r := ‖v‖⁻¹
    have hr : 0 < r := inv_pos.mpr hv'
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have ht : ‖(r : ℂ) • v‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hv'.ne']
    have hs : ⟪(r : ℂ) • x, (r : ℂ) • y⟫_ℂ = ((r ^ 2 * d : ℝ) : ℂ) := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hd]
      push_cast
      ring
    have g := gram_unit h hdim ht (smul_ne_zero hr' hx) (smul_ne_zero hr' hy) hs
    rw [hp v hx hr', hp v hy hr', norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at g
    dsimp [r] at g
    field_simp at g
    apply (eq_div_iff (by positivity)).mpr
    linear_combination g

end Canvas
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
