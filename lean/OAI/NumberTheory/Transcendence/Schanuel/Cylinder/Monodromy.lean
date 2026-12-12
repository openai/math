module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MarkedPoint
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.FiniteCover
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Return disks with cyclic monodromy

Geometry for calibrating a cylinder using Leakage. From a finite group and
a chosen element, build an algebraic cover with markings in log coordinates.
Then make return disks on the base with controlled log lifts.

Not a result claim on its own.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

open Meromorphic Curves Equiv
open Metric Filter Set
open scoped Topology
open Real (exp)
local notation "cexp" => Complex.exp

def line : Line ℂ := .punctured {0}

structure Tower {G : Type} [Group G] (g : G) where
  cover : Cover line
  positive : 0 < cover.deg
  pt {Z : Type} : (G →* Perm Z) → ℂ → Point cover Z
  z {Z : Type} (ρ : G →* Perm Z) (x : ℂ) : (pt ρ x).z = cexp x
  mark {Z : Type} (ρ : G →* Perm Z) (x : ℂ) : range (pt ρ x).mark = range ρ
  move {Z : Type} (ρ : G →* Perm Z) (x y : ℂ) : dist y x < 1 / 2 →
    pt ρ y = (pt ρ x).move (cexp y)
  shift {Z : Type} (ρ : G →* Perm Z) (x : ℂ) (n : ℤ) :
    pt ρ (x + n * tatePeriod) = (pt ρ x).shift (ρ (g ^ n))

lemma pole_iff (z : ℂ) : z ∈ poles line ↔ z = 0 := by
  rw [poles, Line.mem_poles]
  simp [line, Line.punctured]

lemma mem_base (z : ℂ) : z ∈ Base line ↔ z ≠ 0 := by
  rw [Base, U, mem_compl_iff, Finset.mem_coe, pole_iff]

lemma exp_mem (x : ℂ) : cexp x ∈ Base line := (mem_base _).2 (Complex.exp_ne_zero _)

lemma core {x : ℂ} {H : ℝ} (hx : ‖x‖ ≤ H) : Core line H (cexp x) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm x).trans hx
  · rw [(pole_iff z).1 hz, dist_zero_right, Complex.norm_exp, Real.exp_le_exp]
    exact (abs_le.mp ((Complex.abs_re_le_norm x).trans hx)).1

private def down (x : ℂ) : Base line := ⟨cexp x, exp_mem x⟩

private abbrev multiples := AddSubgroup.zmultiples tatePeriod
private abbrev groupD := Multiplicative multiples

private lemma quotient : IsQuotientCoveringMap down groupD := by
  apply IsAddQuotientCoveringMap.toMultiplicative
  suffices ∀ s : Set ℂ, s = {z | z ≠ 0} → (h : ∀ x, cexp x ∈ s) →
      IsAddQuotientCoveringMap (fun x => (⟨cexp x, h x⟩ : s)) multiples from
    this (Base line) (Set.ext mem_base) exp_mem
  rintro _ rfl h
  exact Complex.isAddQuotientCoveringMap_exp

private def deck : ℤ ≃+ multiples :=
  .ofBijective ((zmultiplesHom ℂ tatePeriod).codRestrict multiples (fun n =>
    AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)) (by
    constructor
    · intro n m h
      have h : n • tatePeriod = m • tatePeriod := congrArg Subtype.val h
      simpa [zsmul_eq_mul] using h
    · rintro ⟨x, hx⟩
      obtain ⟨n, h⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact ⟨n, Subtype.ext h⟩)

private lemma near (x y : ℂ) (h : dist y x < 1 / 2) : EllipticReturn.Near quotient x y := by
  have h₀ : x ∈ ball x (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨γ, hγ⟩ := ((convex_ball _ _).isPathConnected ⟨x, h₀⟩).joinedIn x h₀ y h
  have sub : ball (cexp x) ‖cexp x‖ ⊆ Base line := by
    intro z hz
    rw [mem_base]
    rintro rfl
    exact (mem_ball.mp hz).ne (dist_zero_left _)
  have range (t : unitInterval) : cexp (γ t) ∈ ball (cexp x) ‖cexp x‖ := by
    have eq : cexp (γ t) - cexp x = (cexp (γ t - x) - 1) * cexp x := by
      rw [sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]
    rw [mem_ball, dist_eq_norm_sub, eq, norm_mul]
    have ht : ‖γ t - x‖ < 1 / 2 := (dist_eq_norm_sub _ _).symm.trans_lt (hγ t)
    apply mul_lt_of_lt_one_left (norm_pos_iff.mpr (Complex.exp_ne_zero x))
    exact (Complex.norm_exp_sub_one_le (ht.le.trans (by norm_num))).trans_lt (by linarith)
  -- Follow IsCoveringMap.eventually_monodromy_direct (Curves.Cover.Tame).
  unfold EllipticReturn.Near
  rw [← eq_direct (p := γ.map quotient.continuous) (convex_ball _ _) sub range]
  exact quotient.isCoveringMap.monodromy_map (.mk γ)

theorem tower [Cover.RET] {G : Type} [Group G] [Finite G] (g : G) : Nonempty (Tower g) := by
  let e := AddEquiv.toMultiplicative deck
  let ψ := (zpowersHom G g).comp (e.symm : groupD →* Multiplicative ℤ)
  obtain ⟨b⟩ := EllipticReturn.exists_markedCover quotient ψ
  refine ⟨⟨b.cover, b.deg_pos, b.pt, b.z, b.mark, ?_, ?_⟩⟩
  · exact fun ρ x y hy => b.move ρ (near x y hy)
  · intro Z ρ x n
    have eq : x + n * tatePeriod = e (Multiplicative.ofAdd n) • x :=
      (add_comm ..).trans (congrArg (· + x) (zsmul_eq_mul tatePeriod n).symm)
    have val : ψ (e (Multiplicative.ofAdd n)) = g ^ n := by simp [ψ]
    rw [eq, b.equivariant, val]

variable {x y z : ℂ} {H : ℝ}

lemma small (h : 4 ≤ H) : exp (-H) < 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  have : 2 < exp H := by linarith [Real.add_one_le_exp H]
  gcongr

private lemma local_log (hx : ‖x‖ ≤ H / 2) (h : 4 ≤ H)
    (hz : dist z (cexp x) ≤ exp (-2 * H)) :
    ∃ w : ℂ, cexp w = z ∧ dist w x ≤ exp (-H) := by
  let q := (z - cexp x) / cexp x
  have hq : 2 * ‖q‖ ≤ exp (-H) := by
    dsimp only [q]
    rw [norm_div, ← dist_eq_norm_sub, Complex.norm_exp,
      ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    calc
      _ ≤ exp 1 * exp (-2 * H) := by
        have : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
        gcongr
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1]
  have hhalf : ‖q‖ ≤ 1 / 2 := by linarith [small h]
  refine ⟨x + Complex.log (1 + q), ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log]
    · dsimp only [q]
      rw [mul_add, mul_one, mul_div_cancel₀ _ (Complex.exp_ne_zero x)]
      abel
    · exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
        (hhalf.trans_lt (by norm_num)))
  · rw [dist_eq_norm_sub, add_sub_cancel_left]
    linarith [Complex.norm_log_one_add_half_le_self hhalf, norm_nonneg q]

private lemma hit (hx : ‖x‖ ≤ H / 2) (h : 4 ≤ H)
    (hz : dist (cexp z) (cexp x) ≤ exp (-4 * H)) :
    ∃ n : ℤ, dist z (x + n * tatePeriod) ≤ exp (-H) := by
  obtain ⟨w, hw, hclose⟩ := local_log hx h
    (hz.trans (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨n, (hn : z = w + n * tatePeriod)⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp hw.symm
  exact ⟨n, by rw [hn, dist_add_right]; exact hclose⟩

private lemma unique {m n : ℤ} (hm : dist z (x + m * tatePeriod) < 1 / 2)
    (hn : dist z (x + n * tatePeriod) < 1 / 2) : m = n := by
  by_contra h
  have one : 1 ≤ ‖(m : ℂ) - (n : ℂ)‖ := by
    rw [← Int.cast_sub, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have big : 1 ≤ ‖tatePeriod‖ := by
    simp [tatePeriod, abs_of_pos Real.pi_pos]
    linarith [Real.two_le_pi]
  have lt := (dist_triangle_left _ _ _).trans_lt (add_lt_add hm hn)
  rw [dist_add_left, dist_eq_norm_sub, ← sub_mul, norm_mul] at lt
  linarith [one_le_mul_of_one_le_of_one_le one big]

/-- A disk visit: starting in the outer ring of x or y (the caller can
pass y=x), reach near x over the good boundary. Both in log coordinates.
The turn labels specify the return marking. -/
structure Disk (M ω H : ℝ) (x y z : ℂ) where
  f : ℂ → ℂ
  good : Set Circle
  turn : Circle → ℤ
  analytic : AnalyticOnNhd ℂ f (closedBall 0 1)
  center : cexp (f 0) = z
  bound (t : ℂ) : t ∈ closedBall 0 1 → ‖f t‖ ≤ M * H
  away (t : ℂ) : t ∈ closedBall 0 1 → exp (-5 * H) ≤ dist (cexp (f t)) (cexp x)
  close (t : Circle) : t ∈ good → dist (cexp (f t)) (cexp x) ≤ exp (-4 * H)
  small_bad : circleMeasure.real goodᶜ ≤ ω
  locally_eq (t : Circle) : t ∈ good → ∀ᶠ t' in 𝓝 t, t' ∈ good ∧ turn t' = turn t
  start : dist (f 0) y ≤ exp (-H)
  hit (t : Circle) : t ∈ good → dist (f t) (x + turn t * tatePeriod) ≤ exp (-H)

def HasDisks (M ω H : ℝ) : Prop :=
  ∀ x y z : ℂ, ‖x‖ ≤ H / 2 → ‖y‖ ≤ H / 2 → dist z (cexp y) ≤ exp (-2 * H) →
    exp (-3 * H) ≤ dist z (cexp x) → Nonempty (Disk M ω H x y z)

theorem disks (c : DiskReturn.CylinderReturns) (ω : ℝ) (hω : 0 < ω) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ H : ℝ, 4 ≤ H → HasDisks M ω H := by
  obtain ⟨M, hM, go⟩ := c ω hω
  refine ⟨M, hM, fun H hH x y z hx hy hz sep => ?_⟩
  obtain ⟨w, hw, hwy⟩ := local_log hy hH hz
  have bw : ‖w‖ ≤ H := by
    linarith [(norm_sub_norm_le w y).trans_eq (dist_eq_norm_sub _ _).symm, small hH]
  obtain ⟨f, an, f₀, bnd, r⟩ := go H (by linarith) w (cexp x) bw (core (hx.trans (by linarith))).1
  obtain ⟨q, nn, avg, hitq⟩ := r.hit
  let good := {t | q t < 1}
  have close (t : Circle) (ht : t ∈ good) :
      dist (cexp (f t)) (cexp x) ≤ exp (-4 * H) :=
    (hitq t ht).le.trans (Real.exp_le_exp.mpr (by linarith))
  choose! n hn using fun t ht => hit hx hH (close t ht)
  refine ⟨⟨f, good, n, an, by rw [f₀, hw], bnd, ?_, close, ?_, ?_, by rwa [f₀], hn⟩⟩
  · intro t ht
    refine (le_min ?_ ?_).trans (r.avoid t ht)
    · rw [hw]
      exact (Real.exp_le_exp.mpr (by linarith : -5 * H ≤ -3 * H)).trans sep
    · exact Real.exp_le_exp.mpr (by linarith)
  · have intq : MeasureTheory.Integrable q circleMeasure :=
      q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq : goodᶜ = {t | 1 ≤ q t} := by ext; simp [good]
    rw [eq, ← one_mul (circleMeasure.real _)]
    exact (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (.of_forall nn) intq 1).trans avg.le
  · intro t ht
    have cont : ContinuousAt (fun a : Circle => dist (f a) (x + n t * tatePeriod)) t :=
      ((an t (by simp)).continuousAt.comp continuous_subtype_val.continuousAt).dist
        continuousAt_const
    filter_upwards [(isOpen_lt q.continuous continuous_const).mem_nhds ht,
      cont.eventually (gt_mem_nhds ((hn t ht).trans_lt (small hH)))] with t' ht' hd
    exact ⟨ht', unique ((hn t' ht').trans_lt (small hH)) hd⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn
