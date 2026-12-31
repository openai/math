module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SweepCanopy
public import OAI.NumberTheory.Langlands.FramedDefs
public import OAI.NumberTheory.Langlands.Study.StudyWitt
import OAI.NumberTheory.Langlands.LatticeModifications.Terminal
import OAI.NumberTheory.Langlands.Witt.BracketTheory

/-!
# Reading meromorphic coefficients

Scalar analytic functions taking values in Frame. We can clear one such
function uniformly to Witt integral coefficients through any fixed depth.
And near a point of vanishing it is already Witt integral through the depth.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr _root_.OAI.NumberTheory.Langlands.Witt Digit Filter Topology

variable {p : Nat.Primes}

namespace Sheet

open AlgebraicGeometry.Langlands ArithmeticGeometry.Langlands Langlands

variable (X : Sheet p)

def series := (RingHom.pi (X.eval)).range

/-- Scalar analytic functions in Frame. -/
def lit : Subring (X.Pt → FrameC p) :=
  X.series.comap (RingHom.pi fun z => MF.of.comp (Pi.evalRingHom _ z))

lemma mem_series (f) : f ∈ X.series ↔ ∃ a, ∀ z, X.eval z a = f z := by
  simp only [series, RingHom.mem_range, funext_iff]
  rfl

lemma mem_lit (f) : f ∈ X.lit ↔ (fun z => MF.of (f z)) ∈ X.series := Iff.rfl

lemma series_const (c) : (fun _ => c) ∈ X.series := by
  let f := algebraMap (K p) (Ban (K p) X.A)
  rw [mem_series]
  refine ⟨MF.map p f (fun x => (norm_algebraMap' _ x).le) c, fun z => ?_⟩
  unfold eval
  rw [← MF.map_comp]
  have e : (Ban.eval z).toRingHom.comp f = RingHom.id _ := RingHom.ext fun x => (Ban.eval z).commutes x
  simp only [e, MF.map_id]

lemma lit_const (c) : (fun _ => c) ∈ X.lit := by
  rw [mem_lit]
  exact X.series_const _

variable {X}

private lemma lift_lit {f} (h : f ∈ X.lit) :
    ∃ a, ∀ z : X.Pt, terminalEval p z a = f z := by
  rw [mem_lit, mem_series] at h
  obtain ⟨a, g⟩ := h
  have b : ‖a‖ ≤ 1 := by
    apply norm_le_of_merEval
    intro z
    change ‖X.eval z a‖ ≤ _
    rw [g]
    exact MF.norm_of_le_one _
  obtain ⟨a, rfl⟩ := (MF.norm_le_one_iff _).mp b
  refine ⟨a, fun z => MF.of_injective ?_⟩
  simpa only [eval, MF.map_of] using g z

abbrev Ink (X : Sheet p) := WittVector p (unitBall (Ban (K p) X.A))

abbrev tinyEval (z : X.Pt) :=
  unitBall.map (Ban.eval z).toRingHom (Ban.norm_eval_le z)

def pen (z : X.Pt) : X.Ink →+* AinfC p := WittVector.map (tinyEval z)

/-- Clear through the given depth; as Fr.eventually_isInt, over the sheet. -/
lemma clear {f} (h : f ∈ X.lit) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : X.Ink, ∀ z : X.Pt,
      (p.val : FrameC p) ^ n * f z - algebraMap _ _ (pen z w) ∈ ideal p d := by
  obtain ⟨a, ha⟩ := lift_lit h
  let R := Ban (K p) X.A
  obtain ⟨y, hy⟩ := Frame.approx a (d / logP p)
  obtain ⟨k, w, e⟩ := IsLocalization.Away.surj (p.val:X.Ink) y
  have he := congrArg (algebraMap (Laurent p (unitBall R)) (Frame p R)) e
  rw [map_mul, map_natCast, map_pow, map_natCast, ← IsScalarTower.algebraMap_apply, mul_comm] at he
  filter_upwards [eventually_ge_atTop k] with n hn
  let W : X.Ink := (p.val:X.Ink) ^ (n - k) * w
  have i : (p.val:Frame p R) ^ n * a - algebraMap X.Ink _ W ∈ Frame.ideal p R (d / logP p) := by
    unfold W
    rw [map_mul, map_pow, map_natCast, ← he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn, ←mul_sub]
    exact Ideal.mul_mem_left _ _ hy
  refine ⟨W, fun z => ?_⟩
  have t := Frame.map_ideal (f := tinyEval z)
    (.of_le fun _ => Ban.norm_eval_le z _) i
  rw [map_sub, map_mul, map_pow, map_natCast, Frame.map_algebraMap, one_mul] at t
  rw [← ha]
  exact t

open scoped Berk

private lemma norm_stays (f : Ban (K p) X.A) (z : X.Pt)
    {r : ℝ} (hr : 0 < r) (h : ‖Ban.eval z f‖ ≤ r) :
    ∀ᶠ z' in 𝓝 z, ‖Ban.eval z' f‖ ≤ r := by
  obtain ⟨n, a, g, hg⟩ := Ban.approx f r hr
  let N := ringExpChar (K p) ^ n
  have e (x : X.Pt) : x a ∈ Metric.closedBall 0 (r ^ N) ↔ ‖Ban.eval x f‖ ≤ r := by
    have nn : N ≠ 0 := pow_ne_zero _ (by unfold ringExpChar; positivity)
    rw [Metric.mem_closedBall, dist_zero_right, ← (hg x).1, norm_pow,
      pow_le_pow_iff_left₀ (norm_nonneg _) hr.le nn,
      ← dist_zero_right, ← dist_zero_right (Ban.eval x f)]
    constructor
    · exact fun q => (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (hg x).2 q)
    · exact fun q => (IsUltrametricDist.dist_triangle_max _ _ _).trans
        (max_le ((dist_comm _ _).le.trans (hg x).2) q)
  exact Eventually.mono (((Berk.continuous_eval_pt a).tendsto z)
    ((IsUltrametricDist.isOpen_closedBall _ (pow_pos hr N).ne').mem_nhds ((e z).mpr h)))
      fun z' => (e z').mp

lemma near_zero {f} (h : f ∈ X.lit) (z : X.Pt) (hz : f z = 0) (d : ℝ) :
    ∀ᶠ z' in 𝓝 z, IsInt d (f z') := by
  obtain ⟨n, w, hw⟩ := (clear h d).exists
  have all : ∀ i, Deep p ((pen z w).digit i) (d / logP p) := by
    have ha := hw z
    rw [hz, mul_zero, zero_sub, neg_mem_iff, ideal, Frame.algebraMap_mem_ideal] at ha
    exact mem_bracket.mp ha
  have near : ∀ᶠ z' in 𝓝 z, ∀ i < n, Deep p ((pen z' w).digit i) (d / logP p) := by
    refine (eventually_all_finite (Set.finite_Iio n)).mpr fun i _ => ?_
    simp only [pen, WittVector.map_digit] at all ⊢
    exact norm_stays (w.digit i).val z (pRad_pos _ _) (all i)
  have u : IsUnit ((p.val : FrameC p) ^ n) := by
    have a := IsUnit.mk0 (p.val : ℚ_[p.val]) (by exact_mod_cast p.prop.ne_zero)
    simpa using (a.map (algebraMap _ (FrameC p))).pow n
  filter_upwards [near] with z' h'
  obtain ⟨y, hy⟩ := (exists_sub_pow_mem_bracket _ _ n).mpr h'
  refine ⟨y, ((ideal p d).unit_mul_mem_iff_mem u).mp ?_⟩
  rw [mul_sub, ← sub_add_sub_cancel _ (algebraMap (AinfC p) _ (pen z' w))]
  refine add_mem (hw z') ?_
  rw [← Frame.algebraMap_mem_ideal, map_sub, map_mul, map_pow, map_natCast] at hy
  exact hy

lemma study {s : Study (K p)} {V : Set (BLine (K p))} {f : K p → X.Pt}
    (h : ∀ b : Ban (K p) X.A, s.RegOn V (fun t => Ban.eval (f t) b)) (w : X.Ink) :
    s.WRegOn V (fun t => pen (f t) w) := by
  intro i
  simp only [pen, WittVector.map_coeff]
  exact h (w.coeff i).val

end Sheet

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
