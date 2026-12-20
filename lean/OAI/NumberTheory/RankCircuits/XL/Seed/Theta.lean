module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Gauss
public import OAI.NumberTheory.RankCircuits.XL.Seed.Shifted
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Point

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real
open scoped ComplexConjugate

/-! Shifted Gaussian Poisson (cf Zeta.Lattice), then finite Fourier. -/

variable {K : Type} [Field K] [NumberField K]

def smear (t : Y K) : K →+ Arch K → ℝ where
  toFun x σ := exp (t (.mk σ)) * hart σ x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp [mul_add]

def fleck (t : Y K) (x : K) := gau 1 (smear t x)

lemma fleck_pos (t : Y K) (x : K) : 0 < fleck t x := gau_pos ..

lemma fleck_zero (t : Y K) : fleck t 0 = 1 := by simp [fleck, gau, qf]

lemma fleck_summable (J : D K) (t : Y K) :
    Summable (fun x : J.lat ↦ fleck t x) := theta_conv J.fi t

lemma buzz_wave (I : Zeta.FI K) (t : Y K) (x : K) (y : Node I) :
    buzz (y.val * x) =
      Zeta.wave (fun σ ↦ lat I (-t) y (star σ)) (smear t x) := by
  rw [buzz, mul_comm _ x, Zeta.wave]
  congr 2
  rw [← Complex.ofReal_ratCast, ← hart_pairing]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ by
    simp [smear, lat_apply, exp_neg]
    field_simp

lemma fleck_dual {I J : D K} (e : I.fi = dual J.fi) (t : Y K) (x : K) :
    HasSum (fun y : I.lat ↦ buzz (y.val * x) * fleck (-t) y)
      ((exp (Zeta.deg J.fi t) : ℂ) * ↑(∑' z : J.lat, fleck t (x+z))) := by
  change HasSum (fun y : Node I.fi ↦ buzz (y.val * x) * gau 1 (lat I.fi (-t) y))
    ((exp (Zeta.deg J.fi t) : ℂ) * ↑(∑' z : Node J.fi, gau 1 (smear t (x+z.val))))
  rw [e]
  simp_rw [buzz_wave _ t, map_add]
  have := countable_field K
  have hinj : Function.Injective (fun y σ ↦ lat (dual J.fi) (-t) y (star σ)) := by
    intro a b h
    apply lat_inj _ (-t)
    funext σ
    simpa using congrFun h (star σ)
  have h := shifted_poisson (lat_tile J.fi t).some _ hinj (pairing _ _) (by
    simp_rw [gau_star]
    rw [theta_eq J.fi, exp_neg, mul_inv_cancel_left₀ (exp_pos _).ne']
    exact (theta_conv ..).hasSum) (smear t x)
  simp_rw [gau_star] at h
  exact h

namespace Hecke

variable (H : Hecke K)

def theta (J : D K) (t : Y K) := ∑' x : J.lat, H.paint J x * fleck t x

lemma theta_sum (J : D K) (t : Y K) :
    HasSum (fun x : J.lat ↦ H.paint J x * fleck t x) (H.theta J t) :=
  ((fleck_summable J t).of_norm_bounded (fun x ↦ by
    rw [norm_mul, Complex.norm_of_nonneg (fleck_pos ..).le]
    exact mul_le_of_le_one_left (fleck_pos ..).le (H.paint_bound ..))).hasSum

lemma theta_cell (J : D K) (t : Y K) :
    H.theta J t = H.cellSum J (fun x ↦
      H.paint J x * ↑(∑' z : D.lat (J+H.F), fleck t (x+z))) := by
  have h := (J.repEquiv H.nn).hasSum_iff.mpr (H.theta_sum J t)
  rw [← h.tsum_eq, h.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  beta_reduce
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun z ↦ ?_
  rw [Function.comp_apply, D.repEquiv_val, H.paint_period
    (show J.rep H.nn i + z - J.rep H.nn i ∈ D.lat _ by simp)]

lemma theta_dual {I J : D K} (h : H.pad = I + J) (t : Y K) :
    (exp (Zeta.deg (D.fi (J+H.F)) t) : ℂ) * H.theta J t =
      H.gauss * conj (H.theta I (-t)) := by
  have e : I.fi = dual (D.fi (J+H.F)) := by
    rw [← fi_dual, ← H.pad_add, h, add_assoc, add_sub_cancel_right]
  have hh : HasSum (fun y : I.lat ↦ H.four J y * fleck (-t) y)
      ((exp (Zeta.deg (D.fi (J+H.F)) t) : ℂ) * H.theta J t) := by
    rw [theta_cell]
    simp_rw [four, cellSum, Finset.sum_mul, Finset.mul_sum]
    exact hasSum_sum fun i _ ↦ by
      simp_rw [mul_assoc, mul_left_comm (↑(exp _) : ℂ) (H.paint ..)]
      exact (fleck_dual e t _).mul_left _
  exact hh.unique (((H.theta_sum I (-t)).star.mul_left H.gauss).congr_fun fun y ↦ by
    simp [H.four_eq h y.property, mul_assoc])

end Hecke

lemma offset_eq :
    offset K = log (different K).norm / 2 := by
  rw [different_norm, Rat.cast_natCast, offset]
  congr 1
  rw [← log_exp (_ * _), exp_rdLog]
  simp

def pt (J : D K) (t : Y K) : Point K := ⟨J.fi, t⟩
def pj (p : Point K) := FI.fac p.J

@[simp] lemma pj_pt (J : D K) (t : Y K) : pj (pt J t) = J := D.fac_fi _
@[simp] lemma pt_y (J : D K) (t : Y K) : (pt J t).y = t := rfl
@[simp] lemma pt_pj (p : Point K) : pt (pj p) p.y = p := by simp [pt,pj]

lemma pt_meas (J : D K) : Measurable (pt J) := Point.meas_mk J.fi

lemma pt_of_meas {A : Type} [MeasurableSpace A] {f : Point K → A}
    (h : ∀ J, Measurable (fun t ↦ f (pt J t))) : Measurable f :=
  Point.meas_of_mk fun I ↦ by simpa [pt] using h (FI.fac I)

lemma pt_move (J : D K) (t : Y K) (x : Kˣ) :
    (pt J t).move x = pt (J - divisor (x:K)) (t + archLog x) := by
  rw [pt, pt, D.fi_sub, fi_divisor]; rfl

@[elab_as_elim]
lemma pt_rec {motive : Point K → Prop} (h : ∀ J t, motive (pt J t))
    (p : Point K) : motive p := pt_pj p ▸ h (pj p) p.y

namespace D
lemma ln_add (I J : D K) :
    log (D.norm (I+J)) = log I.norm + log J.norm := by
  rw [D.norm_add, Rat.cast_mul, log_mul (by exact_mod_cast I.norm_ne) (by exact_mod_cast J.norm_ne)]

lemma ln_neg (I : D K) : log (D.norm (-I)) = -log I.norm := by simp [D.norm_neg]

end D

namespace Hecke
variable (H : Hecke K)

/-- Centered log degree for this conductor. -/
def b (p : Point K) := p.b + log H.F.norm / 2
def turn (p : Point K) := pt (H.pad - pj p) (-p.y)

lemma ln_cond : log H.cond = log (different K).norm + log H.F.norm := by
  rw [cond, Rat.cast_mul, log_mul (by exact_mod_cast (different K).norm_ne)
    (by exact_mod_cast H.F.norm_ne)]

lemma b_pt (J : D K) (t : Y K) :
    H.b (pt J t) = log H.cond / 2 + log J.norm + sumArch t := by
  change offset K + log J.norm + sumArch t + _ = _
  rw [offset_eq, ln_cond]
  ring

lemma b_meas : Measurable H.b := Point.meas_b.add_const _

lemma b_move (x : Kˣ) (p : Point K) : H.b (p.move x) = H.b p := by simp [b,Point.b_move]

lemma turn_pt (J : D K) (t : Y K) :
    H.turn (pt J t) = pt (H.pad - J) (-t) := by simp [turn]

lemma turn_meas : Measurable H.turn :=
  pt_of_meas fun J ↦ by simp_rw [turn_pt]; exact (pt_meas _).comp (by fun_prop)

lemma turn_turn (p : Point K) : H.turn (H.turn p) = p := by simp [turn]

lemma b_turn (p : Point K) : H.b (H.turn p) = -H.b p := by
  induction p using pt_rec
  rw [turn_pt, b_pt, b_pt, sub_eq_add_neg, D.ln_add, norm_pad, Rat.cast_inv,
    log_inv, D.ln_neg]
  simp only [sumArch, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

lemma turn_move (x : Kˣ) (p : Point K) : H.turn (p.move x) = (H.turn p).move x⁻¹ := by
  have h : divisor (↑(x⁻¹) : K) = -divisor (x:K) := by
    rw [eq_neg_iff_add_eq_zero, ← divisor_mul (Units.ne_zero _) x.ne_zero, Units.inv_mul, divisor_one]
  have e : archLog x⁻¹ = -archLog x := by ext; simp [archLog]
  induction p using pt_rec
  rw [pt_move, turn_pt, turn_pt, pt_move, h, e]
  congr 1 <;> abel

def burst (p : Point K) := H.theta (pj p) p.y
lemma burst_turn (p : Point K) :
    (exp (H.b p) : ℂ) * H.burst p = H.root * conj (H.burst (H.turn p)) := by
  have ne : 0 < (H.F.norm : ℝ) := by exact_mod_cast H.F.norm_pos
  induction p using pt_rec
  rename_i J t
  simp only [turn_pt, burst, pj_pt, pt_y, root]
  rw [div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast (Real.sqrt_pos.2 ne).ne'),
    mul_right_comm, ← H.theta_dual (J := J) (by simp)]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.exp_half (log H.F.norm) |>.trans
    (congrArg Real.sqrt (exp_log ne)), ← exp_add]
  congr 2
  rw [b_pt, ln_cond]
  change _ = offset K + log (D.norm (J + H.F)) + _
  rw [offset_eq, D.ln_add]; ring
