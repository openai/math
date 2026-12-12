import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
A regular smooth Jordan curve admits a polygonal approximation in general position. Bounds on secant
slopes keep the straight-line interpolation embedded.
-/

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

abbrev unitIntervalSet := Icc (0 : ℝ) 1

abbrev PlaneCurve := ℝ→ℂ

structure IsJordanCurve (f : PlaneCurve) : Prop where
 period : Periodic f 1
 cont : Continuous f
 injective_mod_period : ∀ x y : ℝ, x < y → y < x+1 → f x ≠ f y

def HasPositiveSecants (F : ℝ→ ℝ→ ℂ) (r s : ℝ) : Prop :=
 ∃ (N M : Set ℝ), N ∈ nhdsWithin r unitIntervalSet ∧ M ∈ nhds s ∧
 ∃ (ℓ : ℂ→L[ℝ]ℝ)(ε : ℝ), 0 < ε ∧ ∀ t ∈ N, ∀ x ∈ M, ∀ y ∈ M, x ≤ y → ε * (y-x) ≤ ℓ (F t y)-ℓ (F t x)

/-- Can be piecewise-polynomial. -/
structure RegularIsotopy (F : ℝ→ PlaneCurve) : Prop where
 cont : ContinuousOn (Function.uncurry F) (unitIntervalSet ×ˢ univ)
 curve : ∀ t ∈ unitIntervalSet, IsJordanCurve (F t)
 positive_secants : ∀ t ∈ unitIntervalSet, ∀ s, HasPositiveSecants F t s

def RegularlyIsotopic (f g : PlaneCurve) : Prop :=
  ∃ F : ℝ → PlaneCurve, RegularIsotopy F ∧ F 0 = f ∧ F 1 = g

structure PeriodicPartition (n : ℕ) where
 knots : ℤ → ℝ
 strictMono : StrictMono knots
 add_period : ∀ k, knots (k+(n : ℤ)) = knots k+1

structure IsPiecewiseLinear {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) : Prop where
 affine_on_interval : ∀ k : ℤ, ∀ u ∈ unitIntervalSet, f (((1-u)*c.knots k) + u*(c.knots (k+1))) =
                            (1-u) • f (c.knots k) + u • f (c.knots (k+1))

def cross (x y : ℂ) : ℝ := x.re*y.im-x.im*y.re

def InGeneralPosition {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) : Prop :=
 ∀ x y z : ℤ, x < y → y < z → z < x+n → cross (f (c.knots y) - f (c.knots x)) (f (c.knots z) -
     f (c.knots x)) ≠ 0

def earTriangle {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) (k : ℤ) :=
  convexHull ℝ ({f (c.knots (k-1)), f (c.knots k), f (c.knots (k+1))} : Set ℂ)

def IsEar {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) (k : ℤ) : Prop :=
 ∀ y : ℝ, y ∈ Set.Ioo (c.knots (k+1)) (c.knots (k-1+n)) → f y ∉ earTriangle c f k

def IsSimplePolygon {n : ℕ} (c : PeriodicPartition n) (f : PlaneCurve) :=
  IsJordanCurve f ∧ IsPiecewiseLinear c f ∧ InGeneralPosition c f

/-- Contracts for Schoenflies. -/
def HasEarTheorem : Prop :=
  ∀{n : ℕ} (c : PeriodicPartition n)(f : PlaneCurve), IsSimplePolygon c f → 4 ≤ n → ∃ k, IsEar c f k

def HasPolygonalApproximation : Prop :=
  ∀ (f : PlaneCurve), IsJordanCurve f → ContDiff ℝ ∞ f → (∀ x : ℝ, deriv f x ≠ 0) →
            ∃ n : ℕ, ∃ c : PeriodicPartition n, ∃ g : PlaneCurve, 3 ≤ n ∧ RegularlyIsotopic f g ∧
              IsSimplePolygon c g

def HasEarRemoval : Prop :=
  ∀{n : ℕ} (c : PeriodicPartition (n+1))(f : PlaneCurve), IsSimplePolygon c f → 3 ≤ n →
                ∀ k, IsEar c f k → ∃ d : PeriodicPartition n, ∃ g : PlaneCurve,
                  RegularlyIsotopic f g ∧ IsSimplePolygon d g

def IsotopicToCircle (f : PlaneCurve) : Prop :=
  ∃ g : PlaneCurve, IsJordanCurve g ∧ ContDiff ℝ ∞ g ∧ (∀ x : ℝ, deriv g x ≠ 0) ∧
                range g = Metric.sphere 0 1 ∧ RegularlyIsotopic f g

def TriangleIsotopy : Prop := ∀ f c, IsSimplePolygon (n := 3) c f→ IsotopicToCircle f

end

end OAI.Topology.Schoenflies

/-! Basic ℤ indexing. -/

namespace OAI.Topology.Schoenflies

noncomputable section
open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex

variable {n m : ℕ} {f g : PlaneCurve}
namespace PeriodicPartition
variable (c : PeriodicPartition n)

lemma sub_period (k : ℤ) : c.knots (k-(n : ℤ)) = c.knots k - 1 := by
 have h := c.add_period (k-(n : ℤ)); simp only [sub_add_cancel] at h; linarith

lemma add_mul_period (k i : ℤ) : c.knots (k+i*n) = c.knots k + i := by
 induction i using Int.induction_on with
 | zero => simp
 | succ i ih => push_cast; rw [show k+(i+1)*n=(k+i*n)+n from by ring,c.add_period,ih]; push_cast; ring
 | pred i ih => push_cast; rw [show k+(-↑i-1)*n=k+ -↑i*n-n from by ring,c.sub_period,ih]; push_cast; ring

lemma period (p : Periodic f 1) (k i : ℤ) : f (c.knots (k+i*n)) = f (c.knots k) := by
 rw [add_mul_period]; simpa [zsmul_eq_mul] using p.zsmul i (c.knots k)

lemma knot_lt_succ (k : ℤ) : c.knots k < c.knots (k+1) := c.strictMono (lt_add_one _)

lemma unbounded (x : ℝ) : ∃ i j : ℤ, c.knots i < x ∧ x < c.knots j := by
 obtain ⟨i, hi⟩ := exists_int_lt (x - c.knots 0)
 obtain ⟨j, hj⟩ := exists_int_gt (x-c.knots 0)
 exact ⟨0 + i * n, 0+j*n, by rw [add_mul_period]; linarith, by rw [add_mul_period]; linarith⟩

lemma exists_interval (x : ℝ) : ∃ i : ℤ, c.knots i ≤ x ∧ x < c.knots (i+1) := by
 obtain ⟨i, j, u, v⟩ := c.unbounded x
 have P (k : ℕ) : x < c.knots (i+k) → ∃ j, c.knots j ≤ x ∧ x < c.knots (j+1) := by
   induction k with
   | zero => push_cast; simp only [add_zero]; intro v; linarith
   | succ k ih =>
      push_cast; rw [←add_assoc]; intro x'
      by_cases h : c.knots (i+k) ≤ x
      · exact ⟨i+k, h, x'⟩
      exact ih (not_le.mp h)
 exact P (Int.toNat (j-i)) (by
    have o : i ≤ j := le_of_lt (c.strictMono.lt_iff_lt.mp (lt_trans u v))
    rwa [Int.toNat_of_nonneg (sub_nonneg.mpr o), add_sub_cancel])

def interval (k : ℤ) := Icc (c.knots k) (c.knots (k+1))

lemma left_mem_interval (k : ℤ) : c.knots k ∈ c.interval k := left_mem_Icc.mpr (c.knot_lt_succ k).le

lemma right_mem_interval (k : ℤ) : c.knots (k+1) ∈ c.interval k :=
  right_mem_Icc.mpr (c.knot_lt_succ k).le

/-- The fraction of the way along an edge. -/
def fraction (k : ℤ) (x : ℝ) := (x-c.knots k)/(c.knots (k+1)-c.knots k)

@[simp] lemma fraction_left (k : ℤ) : c.fraction k (c.knots k) = 0 := by simp [fraction]

@[simp] lemma fraction_right (k : ℤ) : c.fraction k (c.knots (k+1)) = 1 := by
  simp [fraction, (sub_pos.mpr (c.knot_lt_succ k)).ne']

lemma fraction_mem {k : ℤ} {x : ℝ} (h : x ∈ c.interval k) : c.fraction k x ∈ unitIntervalSet :=
  ⟨div_nonneg (sub_nonneg.mpr h.1) (sub_pos.mpr (c.knot_lt_succ k)).le,
      (div_le_one (sub_pos.mpr (c.knot_lt_succ k))).mpr (sub_le_sub_right h.2 _)⟩

def point (k : ℤ) (x : ℝ) := ((1-x)*c.knots k+x*c.knots (k+1))

lemma point_mem {k : ℤ} {x : ℝ} (h : x ∈ unitIntervalSet) : c.point k x ∈ c.interval k :=
  ⟨by unfold point; nlinarith [h.1, h.2, c.knot_lt_succ k], by unfold point;nlinarith[h.1, h.2, c.knot_lt_succ k]⟩

@[simp] lemma point_fraction (x : ℝ) (k : ℤ) : c.point k (c.fraction k x) = x := by
 dsimp [point, fraction]; field_simp [(sub_pos.mpr (c.knot_lt_succ k)).ne']; ring

@[simp] lemma fraction_point (x : ℝ) (k : ℤ) : c.fraction k (c.point k x) = x := by
 dsimp [point, fraction]; field_simp [(sub_pos.mpr (c.knot_lt_succ k)).ne']; ring

variable (u : ℤ→ℂ)
/-- Coordinate on an edge. -/
def interpolate (k : ℤ) (x : ℝ) : ℂ := (1-c.fraction k x) • u k + c.fraction k x • u (k+1)

theorem continuous_interpolate (k : ℤ) : Continuous (c.interpolate u k) := by
  unfold interpolate fraction;fun_prop

@[simp] lemma interpolate_left (k : ℤ) : c.interpolate u k (c.knots k) = u k := by simp[interpolate]

@[simp] lemma interpolate_right (k : ℤ) : c.interpolate u k (c.knots (k+1)) = u (k+1) := by
  simp[interpolate]

variable {u}

private lemma interpolate_agree {k l : ℤ} {x : ℝ} (p : k ≤ l) (h : x ∈ c.interval k)
    (q : x ∈ c.interval l) :
    c.interpolate u k x = c.interpolate u l x := by
 classical
 rcases p.eq_or_lt with p|p
 · subst l; rfl
 obtain h0 : c.knots l ≤ c.knots (k+1) := q.1.trans h.2
 obtain J := c.strictMono.le_iff_le.mp h0
 obtain rfl : l=k+1 := by omega
 rw [show x = c.knots (k+1) from le_antisymm h.2 q.1]; simp

variable (u)

def polygonalCurve : PlaneCurve := fun x => c.interpolate u ((c.exists_interval x).choose) x

lemma polygonalCurve_eq {k : ℤ} {x : ℝ} (h : x ∈ c.interval k) :
    c.polygonalCurve u x = c.interpolate u k x := by
 have J := (c.exists_interval x).choose_spec
 have J : x ∈ c.interval _ := ⟨J.1, J.2.le⟩
 rcases le_total k (c.exists_interval x).choose with p|p
 · exact (interpolate_agree c p h J).symm
 exact interpolate_agree c p J h

@[simp] lemma polygonalCurve_knot (k : ℤ) : c.polygonalCurve u (c.knots k) = u k := by
  rw [polygonalCurve_eq c u (left_mem_interval ..), interpolate_left]

lemma continuous_polygonalCurve : Continuous (c.polygonalCurve u) := by
 apply continuous_iff_continuousAt.mpr; intro x
 obtain ⟨k, a, h⟩ := c.exists_interval x

 have J (k : ℤ) : ContinuousOn (c.polygonalCurve u) (c.interval k) :=
   (c.continuous_interpolate u k).continuousOn.congr (fun y p => polygonalCurve_eq c u p)
 rcases a.eq_or_lt with a|a
 · subst x; refine ContinuousWithinAt.continuousAt (((J (k-1)).union_of_isClosed (J k) isClosed_Icc isClosed_Icc) _ (Or.inr (c.left_mem_interval _))) ?_
   unfold interval; simp only [sub_add_cancel]
   rw [Icc_union_Icc_eq_Icc (c.strictMono.monotone (show k-1 ≤ k by omega)) h.le]
   exact Icc_mem_nhds (c.strictMono (show k-1 < k from sub_one_lt _)) (c.knot_lt_succ k)
 exact ((J k) _ ⟨a.le, h.le⟩).continuousAt (Icc_mem_nhds a h)

lemma piecewiseLinear_polygonalCurve : IsPiecewiseLinear c (c.polygonalCurve u) := by
 refine ⟨fun k x h => ?_⟩; change c.polygonalCurve u (c.point k x) = _
 rw[polygonalCurve_eq c u (c.point_mem h)]
 simp only [interpolate, fraction_point, polygonalCurve_knot]

theorem periodic_polygonalCurve (p : Periodic u (n : ℤ)) :
    Periodic (c.polygonalCurve u) 1 := fun x => by
 obtain ⟨k, h, w⟩ := c.exists_interval x
 have e : c.knots (k+n+1)=c.knots (k+1)+1 := by rw [show k+n+1=k+1+n by omega,c.add_period]
 rw[polygonalCurve_eq c u (k := k+n) (?_ : x+1 ∈ c.interval (k+n)), polygonalCurve_eq c u (k := k)
     (show x ∈ c.interval k from ⟨h, w.le⟩)]
 · have H : c.fraction (k+n) (x+1) = c.fraction k x := by unfold fraction; rw[c.add_period,e]; ring
   simp only [interpolate, H, p k, show k+n+1 = k+1+n by omega, p (k+1)]
 constructor
 · rw [c.add_period]; linarith
 rw [e]; linarith

end PeriodicPartition

lemma IsPiecewiseLinear.eq_polygonalCurve {c : PeriodicPartition n} (k : IsPiecewiseLinear c f) :
    f = c.polygonalCurve (f∘c.knots) := by
 funext x
 obtain ⟨i, p, j⟩ := c.exists_interval x
 let h : x ∈ c.interval i := ⟨p, j.le⟩
 rw [c.polygonalCurve_eq _ h, PeriodicPartition.interpolate]
 exact ((congrArg f (c.point_fraction x i)).symm).trans (k.affine_on_interval i _
     (c.fraction_mem h))

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies.PolygonalApproximation

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

variable {f g : PlaneCurve} {L : ℂ} {z : ℝ}

lemma continuous_dslope (h : ContDiff ℝ ∞ f) : Continuous (uncurry (dslope f)) :=
  continuous_iff_continuousAt.mpr (by
 rintro ⟨x, y⟩
 rcases eq_or_ne y x with e|e
 · subst y
   apply Metric.nhds_basis_closedBall.tendsto_right_iff.mpr
   intro ε H
   have j : HasStrictDerivAt f (deriv f x) x := h.hasStrictDerivAt (by simp)
   have Y := hasDerivAtFilter_iff_isLittleO.mp j
   have q := Y.bound H
   have v : Continuous (deriv f) := h.continuous_deriv (by simp)
   filter_upwards [q, continuousAt_fst.eventually (v.continuousAt
         (closedBall_mem_nhds _ H))] with ⟨a, b⟩ w u
   change dist (dslope f a b) (dslope f x x) ≤ _
   rcases eq_or_ne b a with i|i
   · subst b; simpa using u
   rw[dslope_same, dist_eq_norm]
   change ‖f a - f b - (a-b) • deriv f x‖ ≤ ε * ‖a-b‖ at w
   have R : (a-b) • (dslope f a b - deriv f x) = f a-f b - (a-b) • deriv f x := by
     rw[smul_sub]; congr 1
     rw[show a-b=-(b-a) by ring, neg_smul, sub_smul_dslope]; simp
   rw [← R, norm_smul] at w
   apply (le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr (sub_ne_zero.mpr i.symm)))
   rwa[mul_comm] at w
 have d : ContinuousAt (fun p : ℝ×ℝ => slope f p.1 p.2) (x, y) := by
   change ContinuousAt (fun p : ℝ×ℝ => _⁻¹ • (f p.2 - f p.1)) _
   refine (ContinuousAt.smul (ContinuousAt.inv₀ (continuousAt_snd.sub continuousAt_fst) ?_)
        ((h.continuous.continuousAt.comp continuousAt_snd).sub (h.continuous.continuousAt.comp continuousAt_fst)))
   exact sub_ne_zero.mpr e
 refine d.congr ?_
 filter_upwards [(isOpen_ne_fun continuous_snd continuous_fst).mem_nhds e] with p w
 exact (dslope_of_ne f w).symm)

def HasPeriodShift (f : PlaneCurve) (L : ℂ) := ∀x, f (x+1) = f x+L

namespace HasPeriodShift
variable (T : HasPeriodShift f L)
include T
lemma periodic_sub_linear : Periodic (fun x : ℝ => f x - x • L) 1 :=
  fun x => by simp only []; rw[T x, add_smul, one_smul]; abel

lemma add_int (x : ℝ) (i : ℤ) : f (x + i) = f x + i • L := by
 have h := T.periodic_sub_linear.zsmul i x
 simp only [zsmul_eq_mul, mul_one] at h
 simp only [add_smul, Int.cast_smul_eq_zsmul] at h
 rw[← sub_add_cancel (f (x+(i : ℝ))) (x • L + i • L), h]; abel

lemma dslope_add_int (x y : ℝ) (i : ℤ) : dslope f (x+i) (y+i) = dslope f x y := by
 let φ(a b : ℝ) : Prop := dslope f (a+i) (b+i) = dslope f a b
 by_cases h : y = x
 · subst y
   rw[dslope_same, dslope_same]
   rw [←deriv_comp_add_const, funext (fun w : ℝ => T.add_int w i), deriv_add_const]
 rw [dslope_of_ne _ (show y+i ≠ x+i by simpa using h), dslope_of_ne _ h]
 change _⁻¹ • (f _-f _) = _⁻¹ • (f _-f _)
 rw[T.add_int x, T.add_int y]
 congr 1 <;> abel_nf

omit T in
private lemma exists_int_shift (x : ℝ) : ∃ i : ℤ, x+i ∈ unitIntervalSet := by
 obtain ⟨m, q, -⟩ := existsUnique_add_zsmul_mem_Ico (a := (1 : ℝ)) zero_lt_one x 0
 exact ⟨m, Ico_subset_Icc_self (by simpa [zsmul_eq_mul] using q)⟩
/-- Uniform over all segments inside slabs of length at most ρ. -/
lemma dslope_uniform_bound (p : ContDiff ℝ ∞ f) {ε : ℝ} (j : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, a ≤ b → b-a < δ → ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      ‖dslope f a b-dslope f x y‖ < ε := by
 let U := Icc (-1 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 3
 obtain ⟨d, h, v⟩ := Metric.uniformContinuousOn_iff.mp
        ((show IsCompact U from isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (continuous_dslope p).continuousOn) ε j
 refine ⟨min d 1, lt_min h zero_lt_one, fun a b l r x hx y hy => ?_⟩
 obtain ⟨k, L, M⟩ := exists_int_shift a
 let w : ℝ := k
 have L : 0 ≤ a+w := L
 have M : a+w ≤ 1 := M
 have R : b-a < d := lt_of_lt_of_le r (min_le_left ..)
 replace r : b-a < 1 := lt_of_lt_of_le r (min_le_right ..)
 have W (x : ℝ)(hx : x ∈ Icc a b) : x+w ∈ Icc (-1 : ℝ) 3 := ⟨by linarith[hx.1], by linarith[hx.2]⟩
 have Z : dist (a+w, b+w) (x+w, y+w) < d := by
    rw [Prod.dist_eq, max_lt_iff]
    dsimp only; rw [Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith[hx.2], by linarith[hx.1]⟩,
        abs_lt.mpr ⟨by linarith[hy.2], by linarith[hy.1]⟩⟩
 have K :=
   v _ (show (a+w, b+w) ∈ U from ⟨W _ (left_mem_Icc.mpr l), W _ (right_mem_Icc.mpr l)⟩) _
     (show (x+w, y+w) ∈ U from ⟨W _ hx, W _ hy⟩) Z
 change dist (dslope f (a+↑k) (b+k)) (dslope f (x+↑k ) (y+k)) < ε at K
 rwa [T.dslope_add_int, T.dslope_add_int, dist_eq_norm] at K
/-- Lower slope of regular curve with possibly L ≠ 0. -/
lemma exists_dslope_lower_bound (p : ContDiff ℝ ∞ f) (u : ∀ x, deriv f x ≠ 0)
    (o : ∀ x y : ℝ, x < y→ y ≤ x+1/2 → f x ≠ f y) :
    ∃ b : ℝ, 0 < b ∧ ∀ x t : ℝ, t ∈ Icc 0 (1/2 : ℝ) → b ≤ ‖dslope f x (x+t)‖ := by
 let V := unitIntervalSet ×ˢ Icc 0 (1/2 : ℝ)
 obtain ⟨⟨x, t⟩, ⟨h, q⟩, r⟩ :=
   (show IsCompact V from isCompact_Icc.prod isCompact_Icc).exists_isMinOn
     (show V.Nonempty from ⟨(0, 0), by norm_num[V, unitIntervalSet]⟩)
     (show ContinuousOn (fun v : ℝ×ℝ => ‖dslope f v.1 (v.1+v.2)‖) V from ((continuous_dslope p).comp
         (continuous_fst.prodMk (continuous_fst.add continuous_snd))).norm.continuousOn)
 refine ⟨_, norm_pos_iff.mpr (show dslope f x (x+t) ≠ 0 from ?_), fun X T' v => ?_⟩
 · dsimp only at h q; rcases q.1.eq_or_lt with j|j
   · subst t; simpa using u x
   rw[dslope_of_ne f (by linarith)]
   intro R; specialize o x (x+t) (by linarith) (by linarith[q.2]); apply o
   apply (sub_eq_zero.mp _).symm
   exact (smul_eq_zero.mp (show _ • (f (x+t)-f x) = 0 from R)).resolve_left
     (ne_of_gt (inv_pos.2 (sub_pos.mpr (by linarith))))
 obtain ⟨i, y⟩ := exists_int_shift X
 specialize r (show (X+i, T') ∈ V from ⟨y, v⟩)
 change _ ≤ ‖dslope f (X+i) (X+i+T')‖ at r
 rwa[show X+(i : ℝ)+T' = X+T'+i by ring, T.dslope_add_int] at r

end HasPeriodShift

end

end OAI.Topology.Schoenflies.PolygonalApproximation

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

namespace PolygonalApproximation
variable {f : PlaneCurve} {L : ℂ} {σ : ℝ}

lemma polygonalCurve_add_period {n : ℕ} (c : PeriodicPartition n) {f : ℤ→ℂ} {L : ℂ}
    (p : ∀ i : ℤ, f (i+n) = f i+L) :
    HasPeriodShift (c.polygonalCurve f) L := fun x => by
 obtain ⟨k, h, w⟩ := c.exists_interval x
 have e : c.knots (k+n+1)=c.knots (k+1)+1 := by rw [show k+n+1=k+1+n by omega,c.add_period]
 rw[c.polygonalCurve_eq f (k := k+n) (?_ : x+1 ∈ c.interval (k+n)), c.polygonalCurve_eq f (k := k)
     (show x ∈ c.interval k from ⟨h, w.le⟩)]
 · have H : c.fraction (k+n) (x+1) = c.fraction k x := by unfold PeriodicPartition.fraction; rw[c.add_period,e]; ring
   simp only [PeriodicPartition.interpolate, H, p k, show k+n+1 = k+1+n by omega, p (k+1), smul_add, sub_smul, one_smul]; abel
 constructor
 · rw [c.add_period]; linarith
 rw [e]; linarith

variable (n : ℕ) [NeZero n]

def uniformPartition : PeriodicPartition n where
 knots x := (x : ℝ)/n
 strictMono i j v := div_lt_div_of_pos_right (by exact_mod_cast v) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))
 add_period x := by
   push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]

variable {n}
namespace Mesh
variable {n : ℕ} [NeZero n]

abbrev VertexPerturbation (n : ℕ) := ZMod n → ℂ

variable (f) (i : ℤ)

def perturbedSample (v : VertexPerturbation n) := f ((uniformPartition n).knots i)+v i

@[simp] lemma perturbedSample_add_period (T : HasPeriodShift f L) (v : VertexPerturbation n) :
    perturbedSample f (i+n) v = perturbedSample f i v+L := by
 unfold perturbedSample; rw[(uniformPartition n).add_period, T]; push_cast; simp; abel

variable {f i}

lemma knot_spacing {n : ℕ} [NeZero n] (k : ℤ) :
    (uniformPartition n).knots (k+1) - (uniformPartition n).knots k = 1 / (n : ℝ) := by
  unfold uniformPartition; push_cast; ring

def HasLipschitzBound (b : ℝ) (f : PlaneCurve) := ∀ x y : ℝ, x ≤ y → ‖f y-f x‖ ≤ b*(y-x)

omit [NeZero n] in
lemma lipschitz_of_piecewise (c : PeriodicPartition n) (u : PlaneCurve) {b : ℝ}
    (θ : ∀ k : ℤ, ∀ x ∈ c.interval k, ∀ y ∈ c.interval k, x ≤ y→‖u y-u x‖ ≤ b*(y-x)) :
    HasLipschitzBound b u :=
  fun x y l => by
 suffices H : ∀ i j : ℤ, x ∈ c.interval i→y ∈ c.interval j→ i ≤ j→‖u y-u x‖ ≤ b*(y-x) by
   obtain ⟨i, v, h⟩ := c.exists_interval x; obtain ⟨j, p, q⟩ := c.exists_interval y
   have E := c.strictMono.lt_iff_lt.mp (lt_of_le_of_lt (le_trans v l) q)
   exact H i j ⟨v, h.le⟩ ⟨p, q.le⟩ (by omega)
 intro i j
 suffices T :
     ∀ w : ℕ, ∀ x : ℝ, x ∈ c.interval i→∀ y : ℝ, y ∈ c.interval (i+w)→x ≤ y→‖u y-u x‖ ≤ b*(y-x) by
  intro X Y p
  apply T (j-i).toNat _ X _ _ l
  rwa[Int.toNat_of_nonneg (sub_nonneg.mpr p), add_sub_cancel]
 intro w; induction w with
 | zero => simpa using θ i
 | succ w ih =>
  intro x h y q k
  push_cast at q
  rw[←add_assoc] at q
  have E := c.strictMono.monotone (show i + 1 ≤ i + w + 1 by omega)
  have A := θ (i+w+1) (c.knots (i+w+1)) (c.left_mem_interval _) y q q.1
  have B := ih x h (c.knots (i+w+1)) (c.right_mem_interval (i+w)) (le_trans h.2 E)
  exact calc
    _ ≤ ‖u y-u (c.knots (i+w+1))‖+‖u (c.knots (i+w+1))-u x‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by linarith

omit [NeZero n] in
lemma polygonalCurve_sub (c : PeriodicPartition n) (v : ℤ→ℂ) {x y} (p : x ∈ c.interval i)
    (q : y ∈ c.interval i) :
    c.polygonalCurve v y-c.polygonalCurve v x = (y-x) • (((c.knots (i+1)-c.knots i)⁻¹) •
        (v (i+1)-v i)) := by
 simp only [c.polygonalCurve_eq v p, c.polygonalCurve_eq v q, PeriodicPartition.interpolate,
     PeriodicPartition.fraction]
 module

theorem exists_approximation_radius (T : HasPeriodShift f L) (p : ContDiff ℝ ∞ f) (e : ℝ)
    (hem : 0 < e) :
 ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀[NeZero n] (_ : 1/(n : ℝ) < δ), ∃ w : ℝ, w > 0 ∧ ∀ v :
   VertexPerturbation n, (∀j,‖v j‖ ≤ w) → HasLipschitzBound e
   (((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v)) - f) := by
 obtain ⟨δ, m, k⟩ := T.dslope_uniform_bound p (show 0 < e/2 by linarith)
 refine ⟨δ, m, fun n _ b => ⟨e/4 * (1/(n : ℝ)), mul_pos (by linarith)
       (by exact div_pos one_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _))),
       fun v h => lipschitz_of_piecewise (uniformPartition n) _ ?_ ⟩⟩
 intro i x hx y hy O
 let a := (uniformPartition n).knots i
 let d := (uniformPartition n).knots (i+1)
 let φ : ℂ := dslope f a d
 let ψ : ℂ := dslope f x y
 have M : a < d := (uniformPartition n).knot_lt_succ i
 let t := v (↑(i+1) : ZMod n)-v i
 have Y : (d-a)⁻¹ • (perturbedSample f (i+1) v-perturbedSample f i v) = φ+(d-a)⁻¹ • t := by
   change (d-a)⁻¹ • ((f d + _) - (f a + _)) = _
   have R : ((f d + v (↑(i+1) : ZMod n)) - (f a +v i)) = (f d-f a)+t := by dsimp[t]; abel
   rw [R, smul_add, ← sub_smul_dslope f a d, inv_smul_smul₀ (sub_pos.mpr M).ne']
 have W :
     ((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v) - f) y -
       ((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v) - f) x =
       (y-x) • ((φ-ψ)+(d-a)⁻¹ • t) := by
   simp only[Pi.sub_apply]; rw [sub_sub_sub_comm _ (f y), polygonalCurve_sub _ _ hx hy, ← sub_smul_dslope f x y]
   change (y-x) • ((d-a)⁻¹ • _) - _ = _
   rw[Y]
   dsimp only[ψ]; module
 have e1 : ‖φ-ψ‖ ≤ e/2 := (k a d M.le (by rw[knot_spacing]; exact b) x hx y hy).le
 have e2 : ‖(d-a)⁻¹ • t‖ ≤ e/2 := by
   rw[norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (sub_pos.2 M)), ←div_eq_inv_mul,
       div_le_iff₀ (sub_pos.2 M), show d-a = 1/(n : ℝ) from knot_spacing i ]
   have U : ‖t‖ ≤ ‖v (↑(i+1) : ZMod n)‖ + ‖v i‖ := norm_sub_le ..
   calc
     ‖t‖ ≤ ‖v (↑(i+1) : ZMod n)‖ + ‖v i‖ := U
     _ ≤ (e/4 * (1/(n : ℝ))) + (e/4 * (1/(n : ℝ))) := add_le_add (h _) (h _)
     _ ≤ _ := le_of_eq (by ring)
 have D := norm_add_le (φ - ψ) ((d-a)⁻¹ • t)
 rw [W, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr O), mul_comm]
 exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr O)

end Mesh
end PolygonalApproximation

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies.PolygonalApproximation

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

namespace Mesh
variable {n : ℕ} [NeZero n] {f : PlaneCurve}

lemma dense_nonvanishing {I : Type*} [Countable I] (G : I→VertexPerturbation n→ℝ)
 (c:∀ i, AnalyticOnNhd ℝ (G i) univ) (x:∀ i: I, ∃ v,G i v ≠ 0) : Dense {v : VertexPerturbation n|∀i, G i v≠0}:= by
 let U:=fun i=> {v | G i v ≠ 0}
 have H : ∀i : I, Dense (U i) := fun i => by
   rw [dense_iff_inter_open]; intro V vobs o
   by_contra! j
   obtain ⟨y, Y⟩ := o
   obtain ⟨z, k⟩ := x i
   apply k
   rw[(c i).eq_of_eventuallyEq (g := (fun _ => 0)) analyticOnNhd_const
       (show G i =ᶠ[𝓝 y] (fun _ => 0) from ?_)]
   filter_upwards [vobs.mem_nhds Y] with w l
   by_contra r
   apply (Set.notMem_empty w)
   exact j ▸ (show w ∈ V∩U i from ⟨l, r⟩)
 rw[show {v|∀i,G i v≠0} = ⋂i,U i from ?_]
 exact dense_iInter_of_isOpen (fun i => isOpen_ne_fun (continuous_iff_continuousAt.mpr
       (fun v => ((c i) v trivial).continuousAt)) continuous_const) H
 ext v; simp [U]

lemma exists_small_nonvanishing {I : Type*} [Countable I] (G : I→VertexPerturbation n→ℝ)
 (c : ∀ i, AnalyticOnNhd ℝ (G i) univ) (x : ∀ i : I, ∃ v, G i v ≠ 0) {δ : ℝ} (ht : 0 < δ) :
 ∃ v : VertexPerturbation n, (∀i,‖v i‖ < δ) ∧ ∀i, G i v ≠ 0 := by
 obtain ⟨v, a, b⟩ :=
   (dense_nonvanishing G c x).inter_open_nonempty (ball 0 δ) isOpen_ball
     (by exact ⟨0, by simpa using ht⟩)
 exact ⟨v, fun i => lt_of_le_of_lt (norm_le_pi_norm ..) ((mem_ball_zero_iff.mp a)), b⟩

def signedArea (i j k : ZMod n) (a b c : ℂ) : VertexPerturbation n→ℝ :=
  fun v => cross ((v j+b)-(v i+a)) ((v k+c)-(v i+a))

lemma analytic_signedArea (i j k : ZMod n) (a b c : ℂ) :
    AnalyticOnNhd ℝ (signedArea i j k a b c) univ := by
 intro v _
 unfold signedArea cross
 simp only [← Complex.reCLM_apply, ← Complex.imCLM_apply]

 have y (i : ZMod n) (c : ℂ) : AnalyticAt ℝ (fun u : VertexPerturbation n => u i + c) v :=
   ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt v).add analyticAt_const
 have U := (y j b).sub (y i a)
 have V := (y k c).sub (y i a)
 exact (((Complex.reCLM.analyticAt _).comp U).mul ((Complex.imCLM.analyticAt _).comp V)).sub
   ((((Complex.imCLM.analyticAt _).comp U).mul ((Complex.reCLM.analyticAt _).comp V)))

omit [NeZero n] in
lemma exists_area_ne_zero (i j k : ZMod n) (r : j ≠ i) (l : k ≠ i) (p : k ≠ j) (a b c : ℂ) :
    ∃ v, signedArea i j k a b c v ≠ 0 := by
 classical
 let B : ZMod n → ℂ := fun t => if t = i then -a else if t = j then 1-b else Complex.I-c
 refine ⟨B, ?_⟩
 simp [signedArea, B, r, l, p, cross]

theorem exists_general_position (n : ℕ) [NeZero n] (f : PlaneCurve) {w : ℝ} (h : 0 < w) :
 ∃ v : VertexPerturbation n, (∀i,‖v i‖ ≤ w) ∧ InGeneralPosition (uniformPartition n)
   ((uniformPartition n).polygonalCurve (fun i => perturbedSample f i v)) := by
 let I := {p : ℤ×ℤ×ℤ // p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < p.1+n}
 let A (i : ℤ) := f ((uniformPartition n).knots i)
 let G : I→VertexPerturbation n→ℝ :=
   fun p => signedArea p.1.1 p.1.2.1 p.1.2.2 (A p.1.1) (A p.1.2.1) (A p.1.2.2)
 have B {i j : ℤ} (l : i < j)(p : j < i+n) : (j : ZMod n) ≠ (i : ZMod n) := by
   intro e; have u : (n : ℤ) ∣ j-i := (ZMod.intCast_eq_intCast_iff_dvd_sub i j n).mp e.symm
   have q := Int.le_of_dvd (show 0 < j-i by omega) u; omega
 obtain ⟨v, Q, Y⟩ := exists_small_nonvanishing G (by rintro ⟨⟨i, j, k⟩, l, p, q⟩; apply analytic_signedArea)
    (by rintro ⟨⟨i, j, k⟩, l, p, q⟩; exact exists_area_ne_zero _ _ _ (B l (by omega)) (B (by omega) q) (B p (by omega)) _ _ _) h
 refine ⟨v, fun i => (Q i).le, fun i j k l p q => ?_⟩
 simp only [PeriodicPartition.polygonalCurve_knot]
 simpa only [G, signedArea, A, perturbedSample, add_comm (f _)] using Y (⟨(i, j, k), l, p, q⟩ : I)

end Mesh

end

end OAI.Topology.Schoenflies.PolygonalApproximation

namespace OAI.Topology.Schoenflies.PolygonalApproximation

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

open Mesh
variable {f g : PlaneCurve} {L : ℂ} {n : ℕ} {b t : ℝ}

def interpolateCurves (f g : PlaneCurve) (t : ℝ) : PlaneCurve := fun a => f a + t • ((g - f) a)

lemma interpolateCurves_sub {x y : ℝ} :
    interpolateCurves f g t y-interpolateCurves f g t x = f y - f x +
      (t • ((g - f) y - (g - f) x)) := by
  unfold interpolateCurves; rw[smul_sub]; abel

lemma secant_error_le (w : HasLipschitzBound b (g-f)) (j : t ∈ unitIntervalSet) {x y : ℝ}
    (O : x ≤ y) :
    ‖interpolateCurves f g t y-interpolateCurves f g t x - (f y - f x)‖ ≤ b * (y-x) := by
 rw [interpolateCurves_sub]; simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg j.1]
 exact (mul_le_of_le_one_left (norm_nonneg _) j.2).trans (w x y O)

lemma hasPositiveSecants {b : ℝ} (v : ContDiff ℝ ∞ f) (pos : 0 < b) (q : HasLipschitzBound b (g-f))
    (d : ∀x, b*2 ≤ ‖deriv f x‖) (x t : ℝ) :
    HasPositiveSecants (interpolateCurves f g) t x := by
 let u := deriv f x; let ℓ := innerSL ℝ u
 let k := 3/2*b * ‖u‖
 have e : b*2 ≤ ‖u‖ := d x
 have w : 0<‖u‖ := by linarith
 have R : ℓ u = ‖u‖*‖u‖ := by simp [ℓ,pow_two]
 have W : ‖ℓ‖ = ‖u‖ := innerSL_apply_norm _ u
 have c : ∀ᶠ y : ℝ×ℝ in 𝓝 (x, x), k < ℓ (dslope f y.1 y.2) :=
   (ℓ.continuous.comp (continuous_dslope v)).continuousAt.eventually
    (lt_mem_nhds (show k<ℓ (dslope f x x) by rw[dslope_same]; change k < ℓ u; rw[R]; exact mul_lt_mul_of_pos_right (by linarith) w))
 obtain ⟨U, p, V, q', r⟩ := mem_nhds_prod_iff.mp c
 refine ⟨unitIntervalSet, U∩V, self_mem_nhdsWithin, inter_mem p q', ℓ, k - b * ‖u‖, sub_pos.mpr ?_,
     fun a A y Y z Z o => ?_⟩
 · change b * _ < _ * _; apply mul_lt_mul_of_pos_right _ w; nlinarith
 have j : k ≤ ℓ (dslope f y z) := le_of_lt (r (a := (y, z)) ⟨Y.1, Z.2⟩)
 have S := ℓ.le_opNorm (interpolateCurves f g a z-interpolateCurves f g a y - (f z - f y))
 have D := S.trans (mul_le_mul_of_nonneg_left (secant_error_le q A o) (norm_nonneg ℓ))
 let m := (z-y) * ℓ (dslope f y z)
 have h : ℓ (f z) - ℓ (f y) = m := by
   rw [← map_sub, ← sub_smul_dslope, map_smul]; rfl
 simp only [map_sub, W, Real.norm_eq_abs] at D
 replace D := (neg_le_abs _).trans D
 dsimp[m] at h
 have B := mul_le_mul_of_nonneg_left j (sub_nonneg.mpr o)
 nlinarith

structure IsStabilityRadius (f : PlaneCurve) (b : ℝ) : Prop where
 positive_secants (g : PlaneCurve) (c : HasLipschitzBound b (g-f)) (x t : ℝ) : HasPositiveSecants (interpolateCurves f g) t x
 lower_lipschitz_bound (g : PlaneCurve) (c : HasLipschitzBound b (g-f)) (x t : ℝ) (T : ℝ) (d : T ∈ unitIntervalSet) (l : t ∈ Icc 0 (1/2 : ℝ)) : b * t ≤ ‖interpolateCurves f g T (x+t)-interpolateCurves f g T x‖

lemma exists_stability_radius (T : HasPeriodShift f L) (d : ContDiff ℝ ∞ f) (p : ∀a, deriv f a ≠ 0)
    (o : ∀ x y : ℝ, x < y→y ≤ x+1/2→f x ≠ f y) :
    ∃ b : ℝ, 0 < b ∧ IsStabilityRadius f b := by
 obtain ⟨b, h, K⟩ := T.exists_dslope_lower_bound d p o
 refine ⟨b/2, half_pos h, fun g c x t => (hasPositiveSecants d (half_pos h) c ?_ x t), ?_⟩
 · intro x
   simpa using K x 0 (by norm_num)
 intro g c x t T d p
 have U := K x t p
 have O : x ≤ x+t := by linarith[p.1]
 have j := secant_error_le c d O; let z := interpolateCurves f g T
 have L := norm_le_norm_sub_add (f (x+t)-f x) (z (x+t)-z x)
 rw[norm_sub_rev (_ - _) (_ - _)] at L
 have l : b*t ≤ ‖f (x+t)-f x‖:= calc
   _ ≤ t * ‖dslope f x (x+t)‖ := by simpa only [mul_comm b t] using mul_le_mul_of_nonneg_left U p.1
   _ = _ := by rw [← sub_smul_dslope f x (x+t),add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.1]
 simp only [add_sub_cancel_left] at j
 dsimp[z] at L
 linarith

lemma IsStabilityRadius.regularIsotopy (ℓ : IsStabilityRadius f b) (e : 0 < b) (g : PlaneCurve)
    (q : HasLipschitzBound b (g-f)) (d : ContDiff ℝ ∞ f) (h : Periodic f 1) (c : Continuous g)
    (r : Periodic g 1) :
    RegularIsotopy (interpolateCurves f g) := by
 refine ⟨(d.continuous.comp continuous_snd |>.add (continuous_fst.smul
         ((c.comp continuous_snd).sub (d.continuous.comp continuous_snd)))).continuousOn,
     fun T v => ?_, fun T _ x => ℓ.positive_secants g q x T⟩
 refine { period x := by simp only [interpolateCurves, Pi.sub_apply, h x, r x], cont := (d.continuous.add ((continuous_const (y := T)).smul (c.sub d.continuous))), injective_mod_period := ?_ }
 intro x y m u H
 by_cases k : y-x ≤ 1/2
 · have J := ℓ.lower_lipschitz_bound g q x (y-x) T v ⟨by linarith, k⟩
   rw [add_sub_cancel, H, sub_self, norm_zero] at J
   nlinarith
 have R : interpolateCurves f g T (x+1) = interpolateCurves f g T x := by simp only[interpolateCurves,Pi.sub_apply,r x,h x]
 have J := ℓ.lower_lipschitz_bound g q y (x+1-y) T v (show _ ∈ _ from ⟨by linarith, by linarith⟩)
 rw [add_sub_cancel, R, H, sub_self, norm_zero] at J
 nlinarith

lemma exists_fine_partition (δ : ℝ) (H : 0 < δ) : ∃ n : ℕ, 3 ≤ n ∧ 1/(n : ℝ) < δ := by
 obtain ⟨n, h⟩ := exists_nat_gt (1/δ)
 use n+3, by omega
 rw [div_lt_iff₀ (by exact_mod_cast Nat.zero_lt_succ (n+2) : (0 : ℝ) < (n+3 : ℕ))]
 rw [div_lt_iff₀ H] at h
 push_cast; nlinarith

lemma exists_polygonal_approximation : HasPolygonalApproximation := by
 intro f p d u
 have t : HasPeriodShift f 0 := fun x => by rw[p.period]; simp
 obtain ⟨b, B, J⟩ :=
   exists_stability_radius t d u (fun x y h k => p.injective_mod_period _ _ h (by linarith))
 obtain ⟨δ, E, K⟩ := exists_approximation_radius t d b B
 obtain ⟨n, a, e⟩ := exists_fine_partition δ E
 have : NeZero n := ⟨by omega⟩
 obtain ⟨w, m, h⟩ := @K n _ e
 obtain ⟨v, W, s⟩ := exists_general_position n f m
 let g := (uniformPartition n).polygonalCurve (fun i => perturbedSample f i v)
 let c := (uniformPartition n).continuous_polygonalCurve (fun i => perturbedSample f i v)
 have r : Periodic g 1 := fun x => by exact ((polygonalCurve_add_period (uniformPartition n) (perturbedSample_add_period f · t _)) x).trans (add_zero _)
 have j := J.regularIsotopy B g (h v W) d p.period c r
 have L : interpolateCurves f g 1 = g := by ext x; simp [interpolateCurves]
 exact ⟨n, uniformPartition n, g, a, ⟨interpolateCurves f g, j, by ext x; simp [interpolateCurves], L⟩, L ▸ j.curve 1 (right_mem_Icc.mpr zero_le_one), (uniformPartition n).piecewiseLinear_polygonalCurve _, s⟩

end

end OAI.Topology.Schoenflies.PolygonalApproximation
