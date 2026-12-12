module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ScalarTheta
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.NormalizedTheta
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Orders of Siegel functions

Product limit at infinity (even for real labels), plus periodicity
on rational grids. Using Mathlib cusp functions to descend holomorphically
once the order is removed.

Also explicit coefficients. For S, noncancellation follows from the
product calculation. For arithmetic of degrees (even periodicity)
we use the series.

See also PeriodRelations/Z/Ks/Units (product order after smoothing, torsion
marking), MixedTate.Elliptic.MCurveExpansion (cusp growth to Laurent
series).

See also the cusp-limit computation and credits in
IteratedPeriods/Iteration/Growth/JExpansion (also using Mathlib Tannery);
for good measure carry the same credit for parallel idioms:

Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck

`descend`: compare positivity-cases idea in Mathlib QExpansion
(`periodic_comp_ofComplex`); also CuspComparison.Scoria. Same trick and
use of cusp API; for good measure carry Mathlib notice too:

Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/

@[expose] public section
noncomputable section

open Metric Filter Set UpperHalfPlane
open scoped Matrix MatrixGroups Topology Real

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open PadicLogarithms.Torus

abbrev Clear (n : ℕ) (x : ℝ) := Cleared ⊥ n x

lemma clear_mk {n : ℕ} {x : ℝ} (z : ℤ) (h : n*x = z) : Clear n x :=
  Subring.mem_bot.mpr ⟨z,h.symm⟩

lemma clear_e {n : ℕ} {x : ℝ} (h : Clear n x) :
    e (x * n : ℂ) = 1 := by
  obtain ⟨k,hk⟩ := h.mem_bot
  rw [mul_comm, show (n:ℂ)*x = k by exact_mod_cast hk, e_int]

def trim (f : ℍ → ℂ) (r : ℝ) (τ : ℍ) : ℂ := f τ * e (-(r:ℂ)*τ)

/-! ## Order arithmetic -/

lemma e_lim_mul {a : ℝ} (ha : 0 < a) : Tendsto (fun τ : ℍ => e (a*τ:ℂ)) atImInfty (𝓝 0) := by
  simpa [mul_comm] using e_lim_div (inv_pos.mpr ha)

lemma analytic_coe_ofComplex (τ : ℍ) :
    AnalyticAt ℂ (fun z => (ofComplex z : ℂ)) τ :=
  analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex τ.2).symm

section

variable {n : ℕ} {f g : ℍ → ℂ} {r s : ℝ} {c d : ℂ}

lemma InitialAt.const_mul (h : InitialAt f r c) (a : ℂ) :
    InitialAt (fun τ => a * f τ) r (a * c) :=
  (Filter.Tendsto.const_mul a h).congr fun _ => (mul_assoc ..).symm

lemma InitialAt.mul (h : InitialAt f r c) (k : InitialAt g s d) :
    InitialAt (fun τ => f τ * g τ) (r+s) (c*d) :=
  (Filter.Tendsto.mul h k).congr fun τ => by
    rw [Complex.ofReal_add, neg_add, add_mul, e_add, mul_mul_mul_comm]

lemma InitialAt.sq (h : InitialAt f r c) :
    InitialAt (fun τ => f τ ^ 2) (2*r) (c^2) := by
  simpa only [two_mul,pow_two] using h.mul h

lemma InitialAt.div (h : InitialAt f r c) (k : InitialAt g s d) (ne : d ≠ 0) :
    InitialAt (fun τ => f τ / g τ) (r-s) (c/d) :=
  (Filter.Tendsto.div h k ne).congr fun τ => by
    rw [Pi.div_apply, Complex.ofReal_sub, neg_sub', sub_mul, e_sub, mul_div_mul_comm]

lemma InitialAt.mono (h : InitialAt f r c) (hrs : s ≤ r) : ∃ d, InitialAt f s d := by
  rcases hrs.eq_or_lt with rfl | lt
  · exact ⟨_, h⟩
  exact ⟨_, (Filter.Tendsto.mul h (e_lim_mul (sub_pos.mpr lt))).congr fun τ => by
    rw [mul_assoc, ← e_add, Complex.ofReal_sub]
    ring_nf⟩

lemma InitialAt.descend (h : InitialAt f r c)
    (hf : ∀ τ : ℍ, DifferentiableAt ℂ (f ∘ ofComplex) τ)
    (hn : 0 < n) (hc : Clear n r)
    (hp : ∀ (τ u : ℍ), (u:ℂ) = τ + n → f u = f τ) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 1) ∧
      ∀ τ : ℍ, u (Function.Periodic.qParam n τ) = trim f r τ := by
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have per : Function.Periodic (trim f r ∘ ofComplex) ((n:ℝ):ℂ) := by
    rw [Complex.ofReal_natCast]
    intro z
    simp only [Function.comp_apply]
    by_cases hz : 0 < z.im
    · rw [ofComplex_apply_of_im_pos (by simpa using hz : 0 < (z+n).im), ofComplex_apply_of_im_pos hz]
      unfold trim
      rw [hp ⟨z,hz⟩ _ rfl]
      change _ * e (_ * (z+n)) = _ * e (_ * z)
      rw [mul_add, e_add, neg_mul (r:ℂ) (n:ℂ), e_neg, clear_e hc, inv_one, mul_one]
    · rw [ofComplex_apply_eq_of_im_nonpos (by simpa using not_lt.mp hz) (not_lt.mp hz)]
  refine ⟨_,differentiableOn_cuspFunction_ball pos per ?_ ?_,
    fun τ => eq_cuspFunction τ pos.ne' per⟩
  · exact fun τ => UpperHalfPlane.mdifferentiableAt_iff.mpr ((hf τ).mul
      (analytic_e (analyticAt_const.mul (analytic_coe_ofComplex τ))).differentiableAt)
  · exact Filter.Tendsto.isBigO_one ℝ h

lemma InitialAt.origin (h : InitialAt f r c) (hn : 0 < n)
    {u : ℂ → ℂ} (hu : ContinuousAt u 0)
    (eq : ∀ τ : ℍ, u (Function.Periodic.qParam n τ) = trim f r τ) :
    u 0 = c :=
  tendsto_nhds_unique ((hu.tendsto.comp (qParam_tendsto_atImInfty
    (Nat.cast_pos.mpr hn))).congr eq) h

end

/-! ## Siegel leading (via product) -/

lemma e_tail (b : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun τ : ℍ => e (b + τ*x : ℂ)) atImInfty (𝓝 0) := by
  simpa [e_add,mul_comm] using (e_lim_mul hx).const_mul (e b)

lemma siegel_head_small (v : Plane ℝ) (lo : 0 ≤ v true) (hi : v true < 1)
    (ne : siegel I v ≠ 0) :
    ∃ c, InitialAt (fun τ => siegel τ v) (secondBernoulli (v true) / 2) c ∧ c ≠ 0 := by
  obtain ⟨c,hc,x⟩ :
      ∃ c, Tendsto (fun τ => e (Z τ v)) atImInfty (𝓝 c) ∧ (c = 1 → ∀ τ, e (Z τ v) = 1) := by
    rcases lo.eq_or_lt with eq|lt
    · simp [Z, ← eq]
    · exact ⟨_,e_tail _ lt, fun h => (zero_ne_one h).elim⟩
  have d : Tendsto (fun τ : ℍ => e (τ-Z τ v)) atImInfty (𝓝 0) :=
    (e_tail (-v false) (sub_pos.mpr hi)).congr fun τ =>
      congrArg e (by unfold Z; push_cast; ring)
  refine ⟨_, (((P_lim hc).const_mul (-e (v false * (v true-1:ℂ) / 2))).mul (P_lim d)).congr
    (fun τ => ?_), ?_⟩
  · simp only [siegel_P,Complex.ofReal_div,Complex.ofReal_ofNat,neg_mul]
    rw [e_add, mul_div_right_comm _ (τ:ℂ), e_neg]
    field_simp [e_ne]
  · have : 1 ≠ c := fun eq => ne (by simp [siegel,x eq.symm])
    simp [e_ne, sub_eq_zero, this]

lemma siegel_shift (τ v t) :
    siegel τ (v + inc t) =
      e ((bracket (inc t) v + signStep t)/2 : ℝ) * siegel τ v := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← odd_eq, odd_shift, odd_eq, mul_left_comm]

lemma siegel_lead {v} (hv : v ∉ range inc) :
    ∃ c, c ≠ 0 ∧ InitialAt (fun τ => siegel τ v) (siegelOrder v) c := by
  let t : Plane ℤ := fun i => ⌊v i⌋
  let w := v - inc t
  have hw : w true = Int.fract (v true) := rfl
  rw [siegelOrder, ← hw]
  have shift τ : siegel τ v = e ((bracket (inc t) w + signStep t)/2 : ℝ) * siegel τ w :=
    (by rw [← siegel_shift, show v = w + inc t from (sub_add_cancel ..).symm])
  simp_rw [shift]
  have hn := (odd_ne_iff I v).mpr hv
  rw [odd_eq, shift] at hn
  obtain ⟨c, h, ne⟩ := siegel_head_small w (Int.fract_nonneg _) (Int.fract_lt_one _)
    (right_ne_zero_of_mul (right_ne_zero_of_mul hn))
  exact ⟨_, mul_ne_zero (e_ne _) ne, h.const_mul _⟩

/-! ## Series leaders -/

lemma cuspD_abs (x) : integerDistance x = |x - round x| :=
  le_antisymm (infDist_le_dist_of_mem (mem_range_self _))
    ((le_infDist (range_nonempty _)).mpr (by rintro _ ⟨z,rfl⟩; exact round_le _ z))

lemma cuspD_nonneg (x) : 0 ≤ integerDistance x := infDist_nonneg

lemma cuspD_add_int (x) (n : ℤ) : integerDistance (x+n) = integerDistance x := by
  simp [cuspD_abs]

lemma cuspD_bound (x) : integerDistance x ≤ 1/2 := cuspD_abs x ▸ abs_sub_round x

lemma cuspD_fract (x) : integerDistance (x+1/2) = |Int.fract x - 1/2| := by
  rw [cuspD_abs, round_eq, add_assoc]
  norm_num
  congr 1
  unfold Int.fract
  ring

lemma cuspD_flip (x) : integerDistance (x+1/2) = 1/2 - integerDistance x := by
  rw [cuspD_fract, cuspD_abs, abs_sub_round_eq_min]
  grind

lemma siegelOrder_sq (v) :
    siegelOrder v = integerDistance (v true + 1/2)^2 / 2 - 1/24 := by
  rw [siegelOrder,secondBernoulli,cuspD_fract,sq_abs]
  ring

lemma etaUnit_P (τ) :
    etaUnit τ = OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch.P (e τ) (e τ) := by
  rw [etaUnit,eta_P,mul_right_comm,neg_div,← e_add,add_neg_cancel,e_zero,one_mul]

lemma etaUnit_ne (τ) : etaUnit τ ≠ 0 := mul_ne_zero (eta_ne _) (e_ne _)

lemma eta_limit : Tendsto etaUnit atImInfty (𝓝 1) := by
  simpa [funext etaUnit_P] using P_lim e_lim

-- Dominated convergence as in Characteristic (Modularity.CM).
lemma FaceTerms.limit (a : FaceTerms) (f : ℍ → ℂ)
    (hs : ∀ τ, HasSum (a.series τ) (f τ * etaUnit τ))
    (lo : ∀ n, a.low ≤ a.degree n) :
    Summable a.tie ∧ InitialAt f a.low a.initial := by
  let F (τ : ℍ) (n) := a.coeff n * e (((a.degree n - a.low : ℝ):ℂ) * τ)
  have s (τ : ℍ) :
      HasSum (F τ) (f τ * etaUnit τ * e (-(a.low:ℂ)*τ)) :=
    ((hs τ).mul_right _).congr_fun fun n => by
      simp [F,series,sub_eq_neg_add,add_mul,e_add]
      ring
  constructor
  · exact (s I).summable.norm.of_norm_bounded fun n => by
      rw [tie]
      split
      next h => simp [F,h,e_zero]
      · simp
  have H : Tendsto (fun τ => ∑' n, F τ n) atImInfty (𝓝 (∑' n, a.tie n)) := by
    apply tendsto_tsum_of_dominated_convergence (s I).summable.norm
    · intro n
      rcases (lo n).eq_or_lt with h | h
      · simp [F,h,e_zero,tie]
      · rw [tie, ite_eq_right h.ne']
        simpa only [mul_zero] using (e_lim_mul (sub_pos.mpr h)).const_mul (a.coeff n)
    · have him : Tendsto im atImInfty atTop := tendsto_comap
      filter_upwards [him.eventually (eventually_ge_atTop I.im)] with τ h n
      dsimp only [F]
      simp only [norm_mul,norm_e,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero]
      have : 0 ≤ a.degree n - a.low := sub_nonneg.mpr (lo n)
      gcongr
      exact h
  rw [InitialAt,← div_one a.initial]
  refine (H.div eta_limit one_ne_zero).congr fun τ => ?_
  rw [Pi.div_apply,(s τ).tsum_eq,mul_right_comm,mul_div_cancel_right₀]
  exact etaUnit_ne _

lemma FaceTerms.good (a : FaceTerms) {f : ℍ → ℂ}
    (hs : ∀ τ, HasSum (a.series τ) (f τ * etaUnit τ))
    (ne : ∀ n, a.coeff n ≠ 0) (x : ℝ) (g : ℝ → ℝ) (hg : StrictMono g)
    (eq : ∀ n, a.degree n = g ((x+n)^2)) (hl : a.low = g (integerDistance x ^ 2)) :
    a.Good f := by
  have lo n : a.low ≤ a.degree n := by
    rw [hl,eq]
    apply hg.monotone
    rw [cuspD_abs,sq_abs,sq_le_sq]
    simpa using round_le x (-n)
  obtain ⟨u,v⟩ := a.limit _ hs lo
  refine ⟨hs,ne,⟨⟨-round x,?_⟩,forall_mem_range.mpr lo⟩, ?_,u,v⟩
  · rw [hl,eq,cuspD_abs,sq_abs,Int.cast_neg,← sub_eq_add_neg]
  intro n m k h en em ek
  have d (i : ℤ) (e : a.degree i = a.low) :
      k = i ∨ x+k = -(x+i) := by
    simpa using sq_eq_sq_iff_eq_or_eq_neg.mp
      (hg.injective (((eq k).symm.trans (ek.trans e.symm)).trans (eq i)))
  rcases d n en with rfl | n'
  · exact .inl rfl
  rcases d m em with rfl | m'
  · exact .inr rfl
  exact (h (by simpa using n'.symm.trans m')).elim

lemma odd_term (τ v n) : (oddFace v).series τ n =
    e (v true * Z τ v / 2 - τ/24) * thetaTerm τ (Z τ v) n := by
  simp only [FaceTerms.series,oddFace,thetaTerm,Z,← e_add]
  congr 1
  push_cast
  ring

lemma even_term (τ v j n) : (columnLeadingTerms v j).series τ n =
    e (v true * Z τ v - τ/24) * evenTerm τ (Z τ v) j n := by
  simp only [FaceTerms.series,columnLeadingTerms,evenTerm,Z,← e_add]
  congr 1
  push_cast
  ring

lemma odd_good (v) : (oddFace v).Good (fun τ => oddNorm τ v) := by
  refine FaceTerms.good _ (fun τ => ?_) (fun n => e_ne _)
    (v true + 1/2) (fun r => r/2 - 1/24)
    (fun x y h => by dsimp only; gcongr) (fun _ => rfl) (siegelOrder_sq v)
  rw [oddNorm,etaUnit,← mul_assoc,div_mul_cancel₀ _ (eta_ne _),
    mul_right_comm, ← e_add, neg_div, ← sub_eq_add_neg]
  exact ((hasSum_theta ..).mul_left _).congr_fun (odd_term τ v)

lemma even_good (v j) : (columnLeadingTerms v j).Good (fun τ => evenNorm τ v j) := by
  refine FaceTerms.good _ (fun τ => ?_) (fun n => e_ne _)
    (v true + j.toNat/2) (fun r => r - 1/24)
    (fun x y h => by dsimp only; gcongr) (fun _ => rfl) rfl
  rw [evenNorm,etaUnit,← mul_assoc,div_mul_cancel₀ _ (eta_ne _),
    mul_right_comm, ← e_add, neg_div, ← sub_eq_add_neg]
  exact ((hasSum_even ..).mul_left _).congr_fun (even_term τ v j)

lemma no_cancel {v} (hv : v ∉ range inc) : (oddFace v).initial ≠ 0 := by
  obtain ⟨c, ne, lead⟩ := siegel_lead hv
  have h := (odd_good v).lead
  simp_rw [odd_eq] at h
  rw [tendsto_nhds_unique h (lead.const_mul Complex.I)]
  exact mul_ne_zero Complex.I_ne_zero ne

/-! ## Degrees -/

lemma clear_bern {n : ℕ} {x : ℝ} (h : Clear n x) :
    Clear (24*n^2) (secondBernoulli x / 2) := by
  obtain ⟨k,hk⟩ := h.mem_bot
  apply clear_mk (12*k^2 - 12*n*k + 2*(n:ℤ)^2)
  unfold secondBernoulli
  push_cast
  rw [← hk]
  ring

lemma FaceTerms.Whole.clear {n} {a : FaceTerms} (w : a.Whole n) (i) :
    Clear n (a.degree i) :=
  (w i).elim fun k h => clear_mk k h

lemma FaceTerms.Good.clear {a : FaceTerms} {f} (h : a.Good f) {n} (w : a.Whole n) :
    Clear n a.low := by
  obtain ⟨i, hi⟩ := h.low.1
  exact hi ▸ w.clear i

lemma FaceTerms.Good.period {a : FaceTerms} {f} (h : a.Good f)
    {n} (w : a.Whole n) {d} (hd : n ∣ d)
    {τ u : ℍ} (eq : (u:ℂ) = τ + d) :
    f u = f τ := by
  have e1 : e u = e τ := e_eq_int d (by push_cast; exact eq)
  have e2 : etaUnit u = etaUnit τ := by rw [etaUnit_P,etaUnit_P,e1]
  apply mul_right_cancel₀ (etaUnit_ne u)
  rw [← (h.series _).tsum_eq, e2, ← (h.series _).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [FaceTerms.series, FaceTerms.series, eq, mul_add, e_add, clear_e ((w.clear i).mono hd), mul_one]

lemma deg_cleared {m} {x} (h : Clear m x) (n : ℤ) :
    Clear (24*m^2) ((x + 1/2 + n)^2/2 - 1/24) := by
  rw [show _ - 1/24 = secondBernoulli (x+(n+1:ℤ))/2 by unfold secondBernoulli; push_cast; ring]
  exact clear_bern (h.add (.of_mem (intCast_mem ..)))

lemma clear_s {m} {v : Plane ℝ} (h : Clear m (v true)) :
    (oddFace v).Whole (24*m^2) :=
  fun i => (deg_cleared h i).mem_bot

/-! ## Siegel descent -/

lemma siegel_cusp {v} (hv : v ∉ range inc) {m : ℕ}
    (hm : 0 < m) (h : (m:ℝ) • v ∈ range inc) :
    ∃ (n : ℕ) (k : ℤ) (u : ℂ → ℂ), 0 < n ∧ (k:ℝ)/n = siegelOrder v ∧
      DifferentiableOn ℂ u (ball 0 1) ∧ u 0 ≠ 0 ∧
      ∀ τ, siegel τ v = let t := e ((τ:ℂ)/n); t ^ k * u t := by
  let n := 24*m^2
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨z,hz⟩ := h
  have c : Clear m (v true) := clear_mk (z true) (congrFun hz.symm true)
  have cl := (odd_good v).clear (clear_s c)
  obtain ⟨a, ne, lead⟩ := siegel_lead hv
  have eq (τ) : siegel τ v = Complex.I⁻¹ * oddNorm τ v := by
    rw [odd_eq, inv_mul_cancel_left₀ Complex.I_ne_zero]
  have hd (τ : ℍ) : DifferentiableAt ℂ ((fun u => siegel u v) ∘ ofComplex) τ := by
    simp_rw [eq, Function.comp_def]
    exact ((analytic_oddNorm (analytic_coe_ofComplex τ) v).differentiableAt.const_mul _)
  obtain ⟨u,hu,equ⟩ := lead.descend hd hn cl
    (fun τ u t => by rw [eq τ, eq u, (odd_good v).period (clear_s c) dvd_rfl t])
  obtain ⟨k,hk⟩ := cl.mem_bot
  have r : (k:ℝ)/n = siegelOrder v :=
    (div_eq_iff (by positivity)).mpr (hk.symm.trans (mul_comm ..))
  refine ⟨n,k,u,hn,r,hu,(lead.origin hn
    (hu.continuousOn.continuousAt (ball_mem_nhds _ one_pos)) equ).trans_ne ne, fun τ => ?_⟩
  simp only [← e_q,Complex.ofReal_natCast] at equ
  dsimp only
  rw [equ, trim, ← r, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast, ← e_int_mul, neg_mul, e_neg,
    show (k:ℂ)*(τ/n) = k/n*τ by ring,
    mul_left_comm, mul_inv_cancel₀ (e_ne _), mul_one]

/-! ## Assembly -/

theorem jacobi_holds : Jacobi where
  theta_sum τ z := (hasSum_theta τ z).summable
  even_sum τ z j := (hasSum_even τ z j).summable
  theta_one := theta_one
  theta_two := theta_two
  theta_three := theta_three
  theta_holo := theta_holo
  eta_ne := eta_ne
  siegel_prod := siegel_prod
  odd_eq := odd_eq
  siegel_lead := siegel_lead
  siegel_cusp := siegel_cusp
  raw_eq := raw_eq
  meromorphic := rawZ_meromorphic
  theta_zero := theta_zero
  theta_deriv := theta_deriv
  addition := addition
  half_pair := half_pair
  half_term := half_term
  det := raw_det
  rawZ_holo := rawZ_holo
  distortion := distortion

theorem jacobiProductLaws_holds (h : Jacobi) : JacobiProductLaws where
  toJacobi := h
  eta_prod τ := by
    rw [eta_P, mul_div_cancel_left₀ _ (e_ne _)]
    exact (OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Poch.P_prod (e_lt τ) _).congr_fun fun n => by rw [pow_succ']
  exp_ne := e_ne
  exp_small hh τ := by
    rw [e_q]
    exact Function.Periodic.norm_qParam_lt_one hh τ.2
  theta_pair _ _ _ := pair_sums (hasSum_theta ..) (hasSum_theta ..)
  even_pair _ _ _ _ _ := pair_sums (hasSum_even ..) (hasSum_even ..)
  Z_bij τ := (basis τ).bijective
  Z_combo _ _ _ _ := by rw [Z_add,Z_smul]
  raw_phase := raw_phase

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
