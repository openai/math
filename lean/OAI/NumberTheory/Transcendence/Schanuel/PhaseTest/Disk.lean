module

public import OAI.Analysis.FiniteMean
public import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Lattice

/-!
# Analytic disk perturbations

A perturbation vanishes at the origin and has bounded mean square on the
circle. Centering the second summand gives an additive bound for products
of label spaces. Elliptic disk estimates also give a continuous loop whose
values lie in geodesically convex hulls of separated approximations.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Real Metric CAT MeasureTheory

structure DiskPerturbation (X : Type*) (B : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero (i : X) : d 0 i = 0
  budget : ∫ z : Circle, meanSq (d z) ∂circleMeasure ≤ B

variable {X Y : Type*} {B B' : ℝ}

namespace DiskPerturbation

variable (s : DiskPerturbation X B)

def zeroPerturbation (X : Type*) : DiskPerturbation X 0 where
  d _ _ := 0
  hol _ := analyticOnNhd_const
  zero _ := rfl
  budget := by simp [meanSq_zero]

theorem cont (i : X) : Continuous (fun z : Circle => s.d z i) :=
  (s.hol i).continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem continuous_boundaryMeanSq [Finite X] : Continuous (fun z : Circle => meanSq (s.d z)) :=
  continuous_meanSq s.cont

include s in
theorem nonneg : 0 ≤ B :=
  le_trans (integral_nonneg (fun _ => meanSq_nonneg _)) s.budget

def mono (h : B ≤ B') : DiskPerturbation X B' :=
  ⟨s.d, s.hol, s.zero, s.budget.trans h⟩

def equiv (e : Y ≃ X) : DiskPerturbation Y B where
  d z i := s.d z (e i)
  hol _ := s.hol _
  zero _ := s.zero _
  budget := by simp only [meanSq_equiv]; exact s.budget

def scale (a : ℂ) : DiskPerturbation X (‖a‖ ^ 2 * B) where
  d z i := a * s.d z i
  hol i := analyticOnNhd_const.mul (s.hol i)
  zero i := by rw [s.zero, mul_zero]
  budget := by
    simp only [meanSq_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left s.budget (sq_nonneg _)

variable [Finite X] [Nonempty X]

def center : DiskPerturbation X B where
  d z i := s.d z i - mean (s.d z)
  hol i := (s.hol i).sub (analytic_mean s.hol)
  zero i := by rw [show s.d 0 = _ from funext s.zero, mean_zero, sub_self]
  budget := by
    have c : Continuous (fun z : Circle => mean (s.d z)) :=
      (analytic_mean s.hol).continuousOn.comp_continuous continuous_subtype_val
        fun z => sphere_subset_closedBall z.property
    refine le_trans ?_ s.budget
    refine integral_mono ?_ (loop_integrable s.continuous_boundaryMeanSq) (fun z => meanSq_center_le _)
    exact loop_integrable (continuous_meanSq fun i => (s.cont i).sub c)

variable [Finite Y] [Nonempty Y]

def prod (t : DiskPerturbation Y B') : DiskPerturbation (X × Y) (B+B') where
  d z i := s.d z i.1 + t.center.d z i.2
  hol _ := (s.hol _).add (t.center.hol _)
  zero _ := by rw [s.zero, t.center.zero, add_zero]
  budget := by
    have mc z : mean (t.center.d z) = 0 := mean_center _
    simp_rw [meanSq_prod_add _ (mc _)]
    rw [integral_add (loop_integrable s.continuous_boundaryMeanSq) (loop_integrable t.center.continuous_boundaryMeanSq)]
    exact add_le_add s.budget t.center.budget

end DiskPerturbation

theorem integral_meanSq_le [Finite X] [Nonempty X] (p : Circle → X → ℂ)
    (cp : ∀ i, Continuous (fun z => p z i))
    (h : ∀ i, ∫ z, ‖p z i‖ ^ 2 ∂circleMeasure ≤ B) :
    ∫ z, meanSq (p z) ∂circleMeasure ≤ B := by
  let := Fintype.ofFinite X
  simp_rw [meanSq_eq, Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum, ← Finset.expect_eq_sum_div_card]
  · exact Finset.expect_le Finset.univ_nonempty fun i _ => h i
  · exact fun i _ => loop_integrable ((cp i).norm.pow _)

open EllipticTwist DiskExit
open scoped UpperHalfPlane

/-- Subtract the value at the center of an analytic disk. -/
def perturbation [Finite X] [Nonempty X] {τ : ℍ} {r ε : ℝ} {p : X → ℂ}
    (P : SimultaneousExit X τ r p B ε) : DiskPerturbation X B where
  d z i := P.d z i - p i
  hol i := (P.hol i).sub analyticOnNhd_const
  zero i := by rw [P.zero, sub_self]
  budget := integral_meanSq_le _
    (fun i => (P.continuous_d i).sub continuous_const) P.moment

/-- Diameter for very fine readings. -/
def phaseRadius (k : ℝ) : ℝ := exp (-4 * k)

theorem phaseRadius_pos (k) : 0 < phaseRadius k := exp_pos _

theorem phaseRadius_le_one {k : ℝ} (hk : 1 ≤ k) : phaseRadius k ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

/-- Continuous loop with separated approximations on a square grid.
Scaling for k and an extra factor R: spacing ≍ 1/(√k R), budget
≲ 1/R², tolerance ≤ phaseRadius/R. -/
structure LatticeLoop (k R B ε : ℝ) (p : X → ℂ) {Y : Type*} [MetricSpace Y] [Space Y]
    (hit : (X → ℂ) → Y) (miss : Y) where
  perturbation : DiskPerturbation X B
  loop : C(Circle, Y)
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  cont : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  mem (z : Circle) (s : Set Y) (hc : Geoconvex s)
    (hh : ∀ d : X → ℂ,
      (∀ i j, d i ≠ d j → (1/2)/(√k * R) ≤ dist (d i) (d j)) →
      (∀ i, dist (p i + perturbation.d z i) (d i) ≤ phaseRadius k / R) →
      hit d ∈ s)
    (hm : 1/4 < q z → miss ∈ s) : loop z ∈ s

universe u v

theorem exists_latticeLoop (ell : Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k R ε : ℝ}, 1 ≤ k → 1 ≤ R → 0 < ε →
      ∀ {X : Type u} [Finite X] [Nonempty X] (p : X → ℂ)
      {Y : Type v} [MetricSpace Y] [Space Y]
      (hit : (X → ℂ) → Y) (miss : Y),
        Nonempty (LatticeLoop k R (C / R^2) ε p hit miss) := by
  obtain ⟨C, c, h⟩ := ell
  refine ⟨C * 9, by positivity, ?_⟩
  intro k R ε hk hR he X _ _ p Y _ _ hit miss
  have k0 : 0 < k := by positivity
  have R0 : 0 < R := by positivity
  let a := √k * R
  have ha : 0 < a := by dsimp [a]; positivity
  let b := (a : ℂ)⁻¹
  have nb : ‖b‖ = a⁻¹ := by simp [b, abs_of_pos ha]
  let τ := UpperHalfPlane.I
  have im : τ.im = 1 := rfl
  have hτ : 1/2 ≤ τ.im := by rw [im]; norm_num
  let r := exp (-(8 * k))
  have hr : 0 < r := exp_pos _
  have r1 : r ≤ 1/8 := by
    dsimp [r]
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (8*k)])
  have r2 : 2 * r ≤ phaseRadius k := by
    rw [← le_div_iff₀ hr, phaseRadius, ← exp_sub]
    linarith [add_one_le_exp (-4*k - -(8*k))]
  have hd : Disks (lat τ) r (C * (9*k)) := by
    refine (h τ hτ r hr).mono ?_
    rw [im, mul_one, show log r = _ from log_exp _, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) c.le
  obtain ⟨P⟩ := hd.cast hτ hr r1 (fun i => a * p i) he
  have eq : ‖b‖ ^ 2 * (C * (9*k)) = C * 9 / R ^ 2 := by
    rw [nb, inv_pow, mul_pow √k, sq_sqrt k0.le]
    field_simp
  let d (n : X → IntRow) (i : X) := b * lat τ (n i)
  refine ⟨⟨((perturbation P).scale b).mono eq.le, P.loop (fun n => hit (d n)) miss,
    P.q, P.nonneg, P.continuous_q, P.small, ?_⟩⟩
  have db (u v : ℂ) : dist (b * u) (b * v) = a⁻¹ * dist u v := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, nb, dist_eq_norm]
  intro z s hc hh hm
  refine P.loop_mem hc (fun hz => hh _ ?_ ?_) hm
  · intro i j ne
    unfold d at *
    have hn : P.n z i ≠ P.n z j := fun e => ne (by rw [e])
    rw [db, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (lat_sep hτ hn) (inv_pos.mpr ha).le
  · intro i
    change dist (p i + b * (P.d z i - a * p i)) (b * _) ≤ _
    have hba : b * a = 1 := inv_mul_cancel₀ (by exact_mod_cast ha.ne')
    rw [mul_sub, ← mul_assoc b, hba, one_mul, add_sub_cancel, db]
    have : R ≤ a := le_mul_of_one_le_left R0.le (by simpa using sqrt_le_sqrt hk)
    rw [← div_eq_inv_mul]
    exact div_le_div₀ (phaseRadius_pos k).le ((P.near z hz i).le.trans r2) R0 this

/-! ## Budget arithmetic -/

structure CircleIntegralBound (f : Circle → ℝ) (B : ℝ) : Prop where
  cont : Continuous f
  le : ∫ z, f z ∂circleMeasure ≤ B

namespace CircleIntegralBound

variable {f g : Circle → ℝ}

theorem mono (h : CircleIntegralBound f B) (le : B ≤ B') : CircleIntegralBound f B' :=
  ⟨h.cont, h.le.trans le⟩

theorem smaller (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ≤ f z) :
    CircleIntegralBound g B :=
  ⟨cg, (integral_mono (loop_integrable cg) (loop_integrable h.cont) le).trans h.le⟩

theorem const (a : ℝ) : CircleIntegralBound (fun _ => a) a :=
  ⟨continuous_const, by simp⟩

theorem add (h : CircleIntegralBound f B) (k : CircleIntegralBound g B') :
    CircleIntegralBound (fun z => f z + g z) (B + B') :=
  ⟨h.cont.add k.cont, by
    rw [integral_add (loop_integrable h.cont) (loop_integrable k.cont)]
    exact add_le_add h.le k.le⟩

theorem mul (h : CircleIntegralBound f B) {a : ℝ} (ha : 0 ≤ a) :
    CircleIntegralBound (fun z => a * f z) (a * B) :=
  ⟨continuous_const.mul h.cont, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le ha⟩

/-- L² contraction. -/
theorem sq (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ^ 2 ≤ f z)
    {a : ℝ} (ha : 0 ≤ a) (bd : a ≤ ∫ z, g z ∂circleMeasure) :
    a ^ 2 ≤ B := by
  have low : CircleIntegralBound (fun z => 2 * a * g z + -(a^2)) B := by
    refine h.smaller (by fun_prop) fun z => le_trans ?_ (le z)
    nlinarith [sq_nonneg (g z - a)]
  have := low.le
  have cp : Continuous (fun z => 2 * a * g z) := by fun_prop
  rw [integral_add (loop_integrable cp) (integrable_const _),
    integral_const_mul, integral_const] at this
  simp only [probReal_univ, one_smul] at this
  nlinarith

theorem sq_center [MetricSpace X] [WSpace X] (h : CircleIntegralBound f B)
    (l : C(Circle, X)) (x : X) (le : ∀ z, dist (l z) x ^ 2 ≤ f z) :
    dist (wCenter l) x ^ 2 ≤ B :=
  h.sq (l.continuous.dist continuous_const) le dist_nonneg (wCenter_dist_le l x)

end CircleIntegralBound

theorem DiskPerturbation.integral_bound [Finite X] (s : DiskPerturbation X B) :
    CircleIntegralBound (fun z : Circle => meanSq (s.d z)) B :=
  ⟨s.continuous_boundaryMeanSq, s.budget⟩

theorem DiskPerturbation.add_integral_bound [Finite X] (s : DiskPerturbation X B) (p : X → ℂ) :
    CircleIntegralBound (fun z : Circle => meanSq (fun i => p i + s.d z i)) (2 * (meanSq p + B)) :=
  (((CircleIntegralBound.const (meanSq p)).add s.integral_bound).mul zero_le_two).smaller
    (continuous_meanSq fun i => continuous_const.add (s.cont i))
    (fun _ => meanSq_add _ _)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
