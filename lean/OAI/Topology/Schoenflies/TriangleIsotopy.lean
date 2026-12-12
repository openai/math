import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Topology.Homotopy.Lifting
import OAI.Topology.Schoenflies.PolygonalApproximation

/-!
Lifting the argument about the centroid gives an isotopy from a nondegenerate triangle to a round
circle.
-/

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

abbrev Parameters := ℝ × ℝ

abbrev Family := Parameters → ℂ

def velocity (F : Family) (s : Parameters) := fderiv ℝ F s (0, 1)

def HasPositiveVelocity (F : Family) (q : Parameters) (ℓ : ℂ →L[ℝ]ℝ) : Prop :=
 ContDiffAt ℝ 1 F q ∧ 0 < ℓ (velocity F q)

lemma hasDerivAt_slice {F : Family} {p : Parameters} (h : ContDiffAt ℝ 1 F p) :
 HasDerivAt (fun x : ℝ => F (p.1, x)) (velocity F p) p.2 := by
 exact (h.differentiableAt (n := 1) (by simp) |>.hasFDerivAt).comp_hasDerivAt p.2
   (show HasDerivAt (fun x : ℝ => (p.1, x)) (0, 1) p.2 from
         HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))

private lemma continuousAt_velocity {F : Family} (r : Parameters) (h : ContDiffAt ℝ 1 F r) :
    ContinuousAt (velocity F) r :=
  (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const

private lemma eventually_positive_derivative {Φ : Family} {p : Parameters} {ℓ : ℂ →L[ℝ]ℝ} (d : ℝ)
    (h : ContDiffAt ℝ 1 Φ p) (k : d < ℓ (velocity Φ p)) :
    ∀ᶠ z in 𝓝 p, HasDerivAt (ℓ ∘ Φ ∘ fun x => (z.1, x)) (ℓ (velocity Φ z)) z.2 ∧ d ≤
      ℓ (velocity Φ z) := by
 filter_upwards [ (ℓ.continuous.continuousAt.comp (continuousAt_velocity p h)).eventually
     (lt_mem_nhds k), h.eventually (by norm_num)] with z l H
 exact ⟨ℓ.hasFDerivAt.comp_hasDerivAt z.2 (hasDerivAt_slice H), le_of_lt l⟩

variable {F : Family} {r s : ℝ} {ℓ : ℂ →L[ℝ]ℝ}

lemma positive_secants_of_one_sided {T : ℝ→PlaneCurve} (l m : Family) (t : Parameters)
    (h : HasPositiveVelocity l t ℓ) (j : HasPositiveVelocity m t ℓ)
    (a : ∀ᶠ z in 𝓝 t, z.1 ∈ unitIntervalSet → (z.2 ≤ t.2 → T z.1 z.2 = l z) ∧
        (t.2 ≤ z.2 → T z.1 z.2 = m z)) :
    HasPositiveSecants T t.1 t.2 := by
 rcases t with ⟨r, s⟩
 obtain ⟨d, D, L, R⟩ : ∃ d > (0 : ℝ), d < ℓ (velocity l (r, s)) ∧ d < ℓ (velocity m (r, s)) := by
   obtain ⟨d, D, T⟩ := exists_between (lt_min h.2 j.2); exact ⟨d, D, (lt_min_iff.mp T).1, (lt_min_iff.mp T).2⟩
 obtain ⟨U, u, V, v, G⟩ :=
   mem_nhds_prod_iff.mp (a.and ((eventually_positive_derivative d h.1 L).and
         (eventually_positive_derivative d j.1 R)))
 obtain ⟨ε, e, W⟩ := Metric.mem_nhds_iff.mp v
 let S := ball s ε
 refine ⟨U∩unitIntervalSet, S, inter_mem (nhdsWithin_le_nhds u) self_mem_nhdsWithin,
     Metric.ball_mem_nhds s e, ℓ, d, D, ?_⟩
 intro k i x p y q w
 let f := fun x : ℝ => ℓ (l (k, x)); let g := fun x : ℝ => ℓ (m (k, x))
 have j (x : ℝ) (Hx : x ∈ S) : HasDerivAt f (ℓ (velocity l (k, x))) x ∧ d ≤ ℓ (velocity l (k, x)) :=
   ((G (a := (k, x)) (And.intro i.1 (W Hx)) : _ ∧ _)).2.1
 have b : ∀ x ∈ S, HasDerivAt g (ℓ (velocity m (k, x))) x ∧ d ≤ ℓ (velocity m (k, x)) :=
   fun x H => ((G (a := (k, x)) (And.intro i.1 (W H)) : _ ∧ _)).2.2
 have F : ∀ x ∈ S, ∀ y ∈ S, x ≤ y→d*(y-x) ≤ f y-f x :=
   (convex_ball s ε).mul_sub_le_image_sub_of_le_deriv
     (fun y t => (j y t).1.continuousAt.continuousWithinAt)
     (fun y t => (j y (interior_subset t)).1.differentiableAt.differentiableWithinAt)
     (fun y t => (j y (interior_subset t)).1.deriv.symm ▸ (j y (interior_subset t)).2)
 have M : ∀ x ∈ S, ∀ y ∈ S, x ≤ y→d*(y-x) ≤ g y-g x :=
   (convex_ball s ε).mul_sub_le_image_sub_of_le_deriv
     (fun y t => (b y t).1.continuousAt.continuousWithinAt)
     (fun y t => (b y (interior_subset t)).1.differentiableAt.differentiableWithinAt)
     (fun y t => (b y (interior_subset t)).1.deriv.symm ▸ (b y (interior_subset t)).2)
 have u (x : ℝ)(p : x ∈ S) (m : x ≤ s) : f x=ℓ (T k x) :=
   congrArg ℓ ((((G (a := (k, x)) (And.intro i.1 (W p)) : _ ∧ _)).1 i.2).1 m).symm
 have o (x : ℝ)(p : x ∈ S)(m : s ≤ x) : g x=ℓ (T k x) :=
   congrArg ℓ ((((G (a := (k, x)) (And.intro i.1 (W p)) : _ ∧ _)).1 i.2).2 m).symm
 by_cases d₁ : y ≤ s
 · rw [← u x p (w.trans d₁), ← u y q d₁]; exact F x p y q w
 have d₁ := le_of_not_ge d₁
 by_cases d₂ : s ≤ x
 · rw[←o _ p d₂, ←o _ q (d₂.trans w)]; exact M x p y q w
 have d₂ := le_of_not_ge d₂
 have K : s ∈ S := Metric.mem_ball_self e
 have L := F x p s K d₂; have R := M s K y q d₁
 rw [u _ p d₂, u _ K le_rfl] at L; rw [o _ q d₁, o _ K le_rfl] at R
 linarith

end

end OAI.Topology.Schoenflies.Triangles

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

variable {c : PeriodicPartition 3} {f : PlaneCurve}
namespace Centroid

variable (c f) in
def vertex : ℤ→ℂ := fun j => f (c.knots j)

variable (c f) in
def centroid : ℂ := (1/3 : ℝ) • (vertex c f 0 + vertex c f 1 + vertex c f 2)

variable (P : IsSimplePolygon c f)
include P
lemma vertex_periodic (i : ℤ) : vertex c f (i+3) = vertex c f i := by
 have e := c.period P.1.period i 1
 norm_num at e; exact e

lemma centroid_eq (i : ℤ) :
    centroid c f = (1/3 : ℝ) • (vertex c f i + vertex c f (i+1) + vertex c f (i+2)) := by
 have rule (k : ℤ) :
     vertex c f (k+1)+vertex c f (k+1+1)+vertex c f (k+1+2) = vertex c f k+vertex c f
       (k+1)+vertex c f (k+2) := by
   rw [show k+1+2 = k+3 by omega, Centroid.vertex_periodic P, show k+1+1 = k+2 by omega]; abel
 induction i using Int.induction_on with
 | zero => rfl
 | succ i h => exact h.trans (congrArg ((1/3:ℝ) • ·) (rule i).symm)
 | pred i h => exact h.trans (by
     obtain H := rule (-(i:ℤ)-1); have x := H; rw [show ((-(i:ℤ)-1:ℤ)+1)=-(i:ℤ) by omega] at H ⊢; exact congrArg ((1/3:ℝ) • ·) H)

variable (c f)

abbrev twiceArea (i : ℤ) := cross (vertex c f (i+1)-vertex c f i) (vertex c f (i+2)-vertex c f i)

variable {c f}

lemma twiceArea_eq (i : ℤ) : twiceArea c f i = twiceArea c f 0 := by
 have rule (k : ℤ) : twiceArea c f (k+1) = twiceArea c f k := by
   unfold twiceArea; rw [show k+1+2 = k+3 by omega, Centroid.vertex_periodic P, show k+1+1 = k+2 by omega]
   simp only [cross, sub_re, sub_im]; ring
 induction i using Int.induction_on with
 | zero => rfl
 | succ i h => rw [rule i,h]
 | pred i h => rw [←rule (-(i:ℤ)-1),show ((-(i:ℤ)-1:ℤ)+1)=-(i:ℤ) by omega,h]

lemma cross_vertex_edge (i : ℤ) :
    cross (vertex c f i-centroid c f) (vertex c f (i+1)-vertex c f i) = (twiceArea c f 0)/3 := by
 rw [←twiceArea_eq P i, centroid_eq P i]
 simp only [twiceArea, cross, sub_re, sub_im, smul_re, smul_im, smul_eq_mul, add_re, add_im]
 ring

lemma twiceArea_ne_zero : twiceArea c f 0 ≠ 0 := P.2.2 0 1 2 (by decide) (by decide) (by norm_num)

variable (c f) in
def centeredEdge (i : ℤ) (x : ℝ) := c.interpolate (vertex c f) i x - centroid c f

variable (c f) in
def edgeVelocity (i : ℤ) := ((c.knots (i+1)-c.knots i)⁻¹ : ℝ) • (vertex c f (i+1)-vertex c f i)

omit P in
lemma centeredEdge_eq (i : ℤ) (x : ℝ) :
    centeredEdge c f i x = vertex c f i-centroid c f + c.fraction i x •
      (vertex c f (i+1)-vertex c f i) := by
 simp only [centeredEdge, PeriodicPartition.interpolate, sub_smul, smul_sub, one_smul]; abel

lemma cross_centeredEdge (i : ℤ) (x : ℝ) :
    cross (centeredEdge c f i x) (vertex c f (i+1)-vertex c f i) = (twiceArea c f 0)/3 := by
 rw [centeredEdge_eq, ←cross_vertex_edge P i]; simp only [cross, add_re, add_im, smul_re, smul_im, smul_eq_mul]; ring

lemma centeredEdge_ne_zero (i x) : centeredEdge c f i x ≠ 0 := by
 intro h; have u := cross_centeredEdge P i x; rw [h] at u
 exact div_ne_zero (twiceArea_ne_zero P) (by norm_num) (u.symm.trans (by simp [cross]))

omit P in
@[fun_prop] lemma smooth_centeredEdge (i : ℤ) : ContDiff ℝ ∞ (Centroid.centeredEdge c f i) := by
  unfold Centroid.centeredEdge PeriodicPartition.interpolate PeriodicPartition.fraction; fun_prop

omit P in
lemma hasDerivAt_centeredEdge (i : ℤ) (x : ℝ) :
    HasDerivAt (centeredEdge c f i) (edgeVelocity c f i) x := by
 convert! ((hasDerivAt_const x (vertex c f i-centroid c f)).add ((((hasDerivAt_id x).sub_const (c.knots i)).div_const (c.knots (i+1)-c.knots i)).smul_const (vertex c f (i+1)-vertex c f i))) using 1
 · exact funext fun y => centeredEdge_eq (c := c) (f := f) i y
 unfold edgeVelocity; rw [one_div]; simp

lemma sub_centroid_eq {i x} (h : x ∈ c.interval i) : f x - centroid c f = centeredEdge c f i x := by
 conv_lhs => lhs; rw [P.2.1.eq_polygonalCurve]
 exact congrArg (·-centroid c f) (c.polygonalCurve_eq _ h)

lemma sub_centroid_ne_zero (x) : f x - centroid c f ≠ 0 := by
  obtain ⟨i, s, t⟩ := c.exists_interval x; rw [sub_centroid_eq P (i := (i)) ⟨s, t.le⟩]; exact centeredEdge_ne_zero P i x

end Centroid

end

end OAI.Topology.Schoenflies.Triangles

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open Centroid
variable {c : PeriodicPartition 3} {f : PlaneCurve} (P : IsSimplePolygon c f)
namespace LogLift
local notation "seg" => Centroid.centeredEdge
local notation "curly" => twiceArea

include P
lemma angularVelocity_pos (r : 0 < curly c f 0) (k : ℤ) (x : ℝ) :
   0 < (edgeVelocity c f k / seg c f k x).im := by
 have e := cross_centeredEdge P k x; have n := normSq_pos.mpr (centeredEdge_ne_zero P k x)
 rw [Complex.div_im, ← sub_div, div_pos_iff]
 refine Or.inl ⟨?_, n⟩
 unfold edgeVelocity; rw [smul_re, smul_im, smul_eq_mul, smul_eq_mul]

 unfold cross at e; have m := mul_pos (inv_pos.mpr (sub_pos.mpr (PeriodicPartition.knot_lt_succ c k))) (show 0 < curly c f 0/3 from by positivity)
 rw [← e] at m;nlinarith only [m]

lemma ratio_mem_slitPlane (k : ℤ) (x : ℝ) : seg c f k x / seg c f k (c.knots k) ∈ slitPlane := by
 let s := c.knots k
 by_cases t : x = s
 · change seg c f k x / seg c f k s ∈ _
   rw [t, div_self (centeredEdge_ne_zero P k s)]; exact one_mem_slitPlane
 have θ : seg c f k x - seg c f k s = ((x-s) • edgeVelocity c f k) := by
   rw [Centroid.centeredEdge_eq, Centroid.centeredEdge_eq, show s = c.knots k from rfl,
       c.fraction_left]
   rw [edgeVelocity]; unfold PeriodicPartition.fraction; rw [div_eq_mul_inv, smul_smul]; simp
 refine Or.inr ?_
 rw [Complex.div_im, ←sub_div]
 refine div_ne_zero ?_ (normSq_pos.mpr (centeredEdge_ne_zero P k s)).ne'
 have K := cross_centeredEdge P k s
 rw [show seg c f k x = _ from eq_add_of_sub_eq' θ]
 intro H
 simp only [add_re, add_im, smul_im, smul_re, smul_eq_mul] at H
 let W := vertex c f (k+1)-vertex c f k
 have m : cross (edgeVelocity c f k) (seg c f k s) ≠ 0 := by
   intro p'; apply twiceArea_ne_zero P
   unfold edgeVelocity cross at p'; rw [smul_im, smul_re, smul_eq_mul, smul_eq_mul] at p'
   have t : (c.knots (k+1)-c.knots k)⁻¹ > 0 := inv_pos.mpr (sub_pos.mpr (c.knot_lt_succ k))
   unfold cross at K
   -- Cancel constant first.
   rcases lt_or_gt_of_ne (twiceArea_ne_zero P) with Q|Q <;> nlinarith [K]
 apply mul_ne_zero (sub_ne_zero.mpr t) m
 unfold cross
 nlinarith

lemma exists_logLift :
    ∃ Y : PlaneCurve, Continuous Y ∧ ∀ x, Complex.exp (Y x) = f x-centroid c f := by
 let F' : C(ℝ, {z : ℂ// z ≠ 0}) :=
   ⟨fun x => ⟨f x-centroid c f, Centroid.sub_centroid_ne_zero P x⟩,
       (P.1.cont.sub continuous_const).subtype_mk _⟩
 obtain ⟨X, ⟨x, u⟩, U⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F' 0
      (Complex.log (f 0-centroid c f)) (Subtype.ext <| Complex.exp_log (Centroid.sub_centroid_ne_zero P 0))
 exact ⟨X, X.continuous, fun x => congrArg Subtype.val (congrFun u x)⟩

variable {Y : PlaneCurve} (p : Continuous Y) (y : ∀ x, Complex.exp (Y x) = f x-centroid c f)

variable (Y c f) in
def edgeLog (i : ℤ) (x : ℝ) := Y (c.knots i) + Complex.log (seg c f i x / seg c f i (c.knots i))
include p y
lemma eqOn_edgeLog (i) : EqOn Y (edgeLog c f Y i) (c.interval i) := by
 let H : PreconnectedSpace (c.interval i) :=
   isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
 let u := seg c f i
 let e := @isCoveringMap_exp
 have W : Continuous (edgeLog c f Y i) := by
   refine continuous_iff_continuousAt.mpr (fun x => ?_)
   exact continuous_const.continuousAt.add <| ((Centroid.smooth_centeredEdge (c:=c) (f:=f) i).continuous.continuousAt.div_const _).clog (ratio_mem_slitPlane P i x)
 have L : (fun x : c.interval i => Y x) = (fun x : c.interval i => edgeLog c f Y i x) :=
   e.eq_of_comp_eq
   (p.comp continuous_subtype_val) (W.comp continuous_subtype_val) (by
     refine funext fun x : c.interval i => Subtype.ext ?_
     change Complex.exp _ = Complex.exp (Y _ + _)
     rw [Complex.exp_add, y, y, sub_centroid_eq P x.prop, sub_centroid_eq P (c.left_mem_interval i),
         Complex.exp_log]
     · field_simp [centeredEdge_ne_zero P i]
     exact div_ne_zero (centeredEdge_ne_zero P i _) (centeredEdge_ne_zero P i _)
   ) ⟨_,c.left_mem_interval i⟩ (by change Y (c.knots i) = edgeLog c f Y i (c.knots i); unfold edgeLog; rw [div_self (centeredEdge_ne_zero P i _),Complex.log_one,add_zero])
 exact fun x hx => congrFun L ⟨x, hx⟩

omit p y in
lemma smooth_edgeLog {Y : PlaneCurve} (i) : ContDiff ℝ ∞ (edgeLog c f Y i) := by
 apply contDiff_iff_contDiffAt.mpr; intro x
 apply contDiffAt_const.add
 exact (Complex.contDiffAt_log (n:=∞) (ratio_mem_slitPlane P i x) |>.restrict_scalars ℝ).comp x
    ((Centroid.smooth_centeredEdge _).contDiffAt.div_const _)

omit p y in
lemma hasDerivAt_edgeLog (i x) :
    HasDerivAt (edgeLog c f Y i) (edgeVelocity c f i / seg c f i x) x := by
 let u := seg c f i
 let q := u (c.knots i)
 have w : q ≠ 0 := centeredEdge_ne_zero P i (c.knots i)
 convert! (HasDerivAt.const_add (Y (c.knots i)) <| ((Centroid.hasDerivAt_centeredEdge _ _).div_const q).clog_real (ratio_mem_slitPlane P i x)) using 1
 apply Eq.symm
 rw [div_div_div_cancel_right₀]
 exact w

variable (h : 0 < curly c f 0)
include h
omit p y in
lemma strictMono_edgeArg (i) : StrictMono (fun x => (edgeLog c f Y i x).im) := by
 apply strictMono_of_deriv_pos
 intro x
 rw [show deriv (fun x => (edgeLog c f Y i x).im) x = _ from (imCLM.hasFDerivAt.comp_hasDerivAt x
       (hasDerivAt_edgeLog (Y := Y) P i x)).deriv]
 exact angularVelocity_pos P h i x

lemma strictMono_liftArg : StrictMono (fun x => (Y x).im) := by
 have W (i : ℤ) : StrictMonoOn (fun x => (Y x).im) (c.interval i) :=
   by
    intro u q a t r; change (Y u).im < (Y a).im; rw [eqOn_edgeLog P p y i q, eqOn_edgeLog P p y i t]; exact strictMono_edgeArg (Y := Y) P h i r
 have F : StrictMono (fun i : ℤ => (Y (c.knots i)).im) :=
    strictMono_int_of_lt_succ (fun i => W i (c.left_mem_interval i) (c.right_mem_interval i) (c.knot_lt_succ i))
 intro x z e
 obtain ⟨i, hi, xi⟩ := c.exists_interval x; obtain ⟨j, hj, zj⟩ := c.exists_interval z
 rcases lt_trichotomy i j with p|p|p
 · exact (W i ⟨hi, xi.le⟩ (c.right_mem_interval i) xi).trans_le
     (le_trans (F.monotone (show i+1 ≤ j by omega)) ((W j).monotoneOn (c.left_mem_interval j)
         ⟨hj, zj.le⟩ hj))
 · subst j; exact W i ⟨hi, xi.le⟩ ⟨hj, zj.le⟩ e
 exfalso; exact not_lt.mpr (le_trans (c.strictMono.monotone (show j+1 ≤ i by omega)) hi) (e.trans zj)

-- Lift one turn exactly.
lemma logLift_at_first : Y (c.knots 0 + 1) = Y (c.knots 0)+2*Real.pi*Complex.I := by
 let L (i : ℤ) := c.knots i
 have w (i : ℤ) : (Y (L (i+1))).im ≤ (Y (L i)).im + Real.pi := by
   rw [eqOn_edgeLog P p y i (c.right_mem_interval i)]
   simp only [edgeLog, add_im, log_im]; exact add_le_add le_rfl (arg_le_pi _)
 obtain ⟨N,G⟩ := Complex.exp_eq_exp_iff_exists_int.mp (show Complex.exp _=Complex.exp _ from calc
   exp (Y (c.knots 0 + 1)) = f (c.knots 0+1)-centroid c f := y _
   _ = exp (Y (c.knots 0)) := by rw [y,P.1.period ..])
 have t : N = 1 := by
   have V := (strictMono_liftArg P p y h (show L 0 < c.knots 0 + 1 from lt_add_one _))
   let z := (Y (L 0+1)).im
   have A := w 0; have B := w (0+1); have C := w (0+1+1)
   have I : z = (Y (L 0)).im + (N : ℝ)*(2*Real.pi) := by
      dsimp only [z, L]
      simp [G]
   have K : z ≤ (Y (L 0)).im + 3*Real.pi := by
      have v : L 0+1 = L (0+1+1+1) := (show c.knots (0+3) = _ from c.add_period 0).symm
      unfold z; rw [v]; linarith
   refine le_antisymm (le_of_not_gt fun n => ?_) (le_of_not_gt fun m => ?_)
   · have n : (2:ℝ)≤N:=by exact_mod_cast (show 2 ≤ N by omega)
     nlinarith [Real.pi_pos]
   · have e : (N:ℝ)≤0 := by exact_mod_cast (show N≤0 by omega)
     have Q : (Y (L 0)).im < z := V
     nlinarith [Real.pi_pos]
 subst N; simpa using G

lemma logLift_add_one (x) : Y (x+1) = Y x+2*Real.pi*Complex.I := by
 let F := fun x : ℝ => Y (x+1)
 let H := fun x : ℝ => Y x+2*Real.pi*Complex.I
 have e := Complex.isCoveringMap_exp
 have P' : F = H :=
   e.eq_of_comp_eq (p.comp (continuous_id.add continuous_const)) (p.add continuous_const) (by
    refine funext fun x => Subtype.ext ?_
    change Complex.exp _ = Complex.exp _
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, y, y, P.1.period ..]) (c.knots 0) (logLift_at_first P p y h)
 exact congrFun P' x

end LogLift

end

end OAI.Topology.Schoenflies.Triangles

namespace OAI.Topology.Schoenflies.Triangles

open Set Function Filter _root_.Topology Metric Module Complex
open scoped ContDiff NNReal _root_.Topology Function Complex Real
noncomputable section

open Centroid LogLift
namespace RadialIsotopy
variable {c : PeriodicPartition 3} {f : PlaneCurve} (P : IsSimplePolygon c f)
  (h : 0 < twiceArea c f 0)
variable {Y : PlaneCurve} (p : Continuous Y) (y : ∀ x, Complex.exp (Y x) = f x-centroid c f)

def fullTurn : ℂ := 2*Real.pi*Complex.I

lemma fullTurn_im : fullTurn.im = 2*Real.pi := by simp [fullTurn]

@[simp] lemma fullTurn_re : fullTurn.re = 0 := by simp [fullTurn]

lemma exp_fullTurn : exp fullTurn = 1 := Complex.exp_two_pi_mul_I

lemma fullTurn_ne_zero : fullTurn ≠ 0 :=
  fun h => (ne_of_gt Real.two_pi_pos) ((h ▸ fullTurn_im).symm)

variable (Y) in
def logInterpolation (x : ℝ×ℝ) : ℂ := (1-x.1) • Y x.2 + x.1 • (x.2 • fullTurn)

def radialInterpolation (w : ℂ) (F : PlaneCurve) (t : ℝ×ℝ) :=
  (1-t.1) • w + exp (logInterpolation F t)

variable {l : ℂ}

private lemma logInterpolation_im (d : ℝ) (e : ℝ) (T : PlaneCurve) :
    (logInterpolation T (d, e)).im = (1-d)*(T e).im+d*(e*(2*Real.pi)) := by
  simp [logInterpolation, fullTurn_im]
include P p y h
private lemma logInterpolation_shift (t : ℝ) (x : ℝ) :
    logInterpolation Y (t, x+1) = logInterpolation Y (t, x) + fullTurn := by
  simp only [logInterpolation, logLift_add_one P p y h x, fullTurn]
  module

lemma radialInterpolation_periodic (t : ℝ) :
    Periodic (fun x => radialInterpolation l Y (t, x)) 1 := by
 intro x; unfold radialInterpolation; simp only; rw [logInterpolation_shift P h p y t x]
 rw [Complex.exp_add, exp_fullTurn, mul_one]

lemma strictMono_argument (t) (u : t ∈ unitIntervalSet) :
    StrictMono (fun x : ℝ => (logInterpolation Y (t, x)).im) := by
 intro x z j
 change (logInterpolation Y (t, x)).im < (logInterpolation Y (t, z)).im; rw [logInterpolation_im, logInterpolation_im]
 have d := strictMono_liftArg P p y h j
 change (Y x).im < (Y z).im at d
 rcases u with ⟨s, k⟩
 rcases eq_or_lt_of_le k with k|k
 · subst t; simpa using mul_lt_mul_of_pos_right j Real.two_pi_pos
 nlinarith [Real.two_pi_pos,mul_lt_mul_of_pos_left d (show 0<1-t by linarith), mul_le_mul_of_nonneg_left (le_of_lt <| mul_lt_mul_of_pos_right j Real.two_pi_pos) s]

lemma isJordanCurve_radialInterpolation (t) (u : t ∈ unitIntervalSet) :
    IsJordanCurve (fun x : ℝ => radialInterpolation l Y (t, x)) := by
 refine ⟨radialInterpolation_periodic P h p y t, (Continuous.add (show Continuous fun x :
         ℝ => (1-t) • l from continuous_const)
           ((Continuous.add (show Continuous (fun x:ℝ=> (1-t) • Y x) from (continuous_const (y:=1-t)).smul p) (show Continuous fun x:ℝ=> t • x • fullTurn by fun_prop)).cexp)),?_⟩
 intro x z e f k
 unfold radialInterpolation at k; dsimp only at k
 obtain ⟨n, j⟩ := Complex.exp_eq_exp_iff_exists_int.mp (add_left_cancel k)
 have Q := strictMono_argument P h p y t u e; have W := strictMono_argument P h p y t u f
 dsimp only at Q W
 rw [logInterpolation_shift P h p y t x, add_im, fullTurn_im] at W
 have e := congrArg Complex.im j
 simp [mul_assoc] at e
 rcases le_or_gt 0 n with b|b
 · have N : 0≤(n:ℝ) := by exact_mod_cast b
   nlinarith [Real.two_pi_pos]
 have N : (n:ℝ)≤-1 := by exact_mod_cast (show n ≤ -1 by omega)
 nlinarith [Real.two_pi_pos]

private def angularProjection (t : ℝ × ℝ) : ℂ→L[ℝ]ℝ :=
  imCLM ∘L ((ContinuousLinearMap.lsmul ℝ ℂ) (Complex.exp (logInterpolation Y t))⁻¹)

private lemma hasPositiveVelocity (i : ℤ) (s : ℝ × ℝ) (t : s.2 ∈ c.interval i)
    (u : s.1 ∈ unitIntervalSet) :
 HasPositiveVelocity (radialInterpolation l (edgeLog c f Y i)) s
   (angularProjection (Y := Y) s) := by
 let d := Centroid.edgeVelocity c f i / Centroid.centeredEdge c f i s.2
 have j : 0 < Complex.im d := angularVelocity_pos P h i s.2
 let x := s.2; let t' := s.1
 let v := edgeLog c f Y i
 have L := smooth_edgeLog (Y := Y) P i
 have m : ContDiff ℝ ∞ (radialInterpolation l v) := by unfold radialInterpolation logInterpolation; fun_prop
 constructor
 · exact m.contDiffAt.of_le (by simp)
 let F := logInterpolation v s
 have eq : F=logInterpolation Y s := by unfold F logInterpolation; rw [eqOn_edgeLog P p y i t]
 change 0 < angularProjection (Y := Y) s _
 unfold angularProjection
 change 0 < (((exp (logInterpolation Y s))⁻¹)*(velocity _ s)).im
 have K :
     HasDerivAt (fun x => radialInterpolation l v (s.1, x)) (exp F * ((1-s.1) • d + s.1 • fullTurn))
       s.2 := by
    have t :=
      HasDerivAt.cexp (HasDerivAt.add (HasDerivAt.const_smul (1-s.1)
            (hasDerivAt_edgeLog (Y := Y) P i s.2)) (HasDerivAt.const_smul s.1
            ((hasDerivAt_id s.2).smul_const fullTurn)))
    convert! HasDerivAt.const_add ((1-s.1) • l) t using 1
    simp [v, F, logInterpolation, d]
 rw [←eq, ← show exp F * ((1-s.1) • d + s.1 • fullTurn) = velocity
     (radialInterpolation l (edgeLog c f Y i)) s from K.unique
     (hasDerivAt_slice (m.contDiffAt.of_le (by simp))), ← mul_assoc,
     inv_mul_cancel₀ (exp_ne_zero F), one_mul]
 simp only [add_im, smul_im, smul_eq_mul, fullTurn_im]
 rcases u.1.eq_or_lt with q|q
 · rw [← q]; simpa
 have c := mul_nonneg (sub_nonneg.mpr u.2) j.le
 exact add_pos_of_nonneg_of_pos c (mul_pos q Real.two_pi_pos)

lemma hasPositiveSecants (r s : ℝ) (h' : r ∈ unitIntervalSet) :
    HasPositiveSecants (curry (radialInterpolation l Y)) r s := by
  obtain ⟨i, u, v⟩ := c.exists_interval s
  rcases u.eq_or_lt with u|u
  · subst s
    let q := (r, c.knots i)
    have a0 : c.knots (i-1) < c.knots i := c.strictMono (by omega)
    have d₁ : q.2 ∈ c.interval i := c.left_mem_interval i
    have d₂ : q.2∈c.interval (i-1) := by simpa [q,PeriodicPartition.interval] using c.right_mem_interval (i-1)
    refine positive_secants_of_one_sided _ _ (r, c.knots i) (hasPositiveVelocity (l := l) P h p y
        (i-1) q d₂ h') (hasPositiveVelocity (l := l) P h p y i q d₁ h') ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ge_nhds a0),
        continuous_snd.continuousAt.eventually (eventually_le_nhds v)] with ⟨a, b⟩ x y2 k
    refine ⟨fun b' => ?_, fun a' => ?_⟩
    · change radialInterpolation l Y _ = _
      unfold radialInterpolation logInterpolation; rw [eqOn_edgeLog P p y (i-1) (show b ∈ c.interval _ from ⟨x, by simpa using b'⟩)]
    change radialInterpolation l Y _ = _
    unfold radialInterpolation logInterpolation; rw [eqOn_edgeLog P p y i (And.intro a' y2)]
  let d := (hasPositiveVelocity (l := l) P h p y i (r, s) ⟨u.le, v.le⟩ h')
  refine positive_secants_of_one_sided _ _ (r, s) d d ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ge_nhds u),
      continuous_snd.continuousAt.eventually (eventually_le_nhds v)] with ⟨a, b⟩ x y2 k
  have m : radialInterpolation l Y (a,b)=radialInterpolation l (edgeLog c f Y i) (a,b) := by unfold radialInterpolation logInterpolation; rw [eqOn_edgeLog P p y i (And.intro x y2)]
  exact ⟨fun _ => m, fun _ => m⟩

lemma regularIsotopy : RegularIsotopy (curry (radialInterpolation l Y)) := by
 have d : Continuous (logInterpolation Y) :=
   ((continuous_const.sub continuous_fst).smul (p.comp continuous_snd)).add
   (continuous_fst.smul (continuous_snd.smul (continuous_const (y := fullTurn))))
 exact ⟨( ((continuous_const.sub continuous_fst).smul continuous_const).add
   (Complex.continuous_exp.comp d)).continuousOn, fun t u => isJordanCurve_radialInterpolation P h p y t u, fun r t s => hasPositiveSecants P h p y r s t⟩

def circleParam (x : ℝ) := exp (x • fullTurn)

omit P p y h in
@[simp] lemma circleParam_mem (x : ℝ) : circleParam x ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.mpr (by simp [circleParam, Complex.norm_exp, fullTurn_re])

omit P p y h in
lemma range_circleParam : range circleParam = sphere (0 : ℂ) 1 := by
 ext x; constructor
 · rintro ⟨y, rfl⟩; exact circleParam_mem y
 intro w; have r := mem_sphere_zero_iff_norm.mp w
 let t := arg x/(2*Real.pi)
 refine ⟨t, ?_⟩; unfold circleParam
 rw [show t • fullTurn = (arg x : ℂ) * Complex.I from ?_]
 · simpa [r] using norm_mul_exp_arg_mul_I x
 simp only [real_smul, fullTurn, t, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
 have e : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
 field_simp

omit P p y h in
lemma deriv_circleParam_ne_zero (x) : deriv circleParam x ≠ 0 := by
 have K := ((hasDerivAt_id x).smul_const fullTurn).cexp.deriv
 change deriv _ _ ≠ _
 rw [show deriv circleParam x = circleParam x*fullTurn from ?_]
 · exact mul_ne_zero (exp_ne_zero _) fullTurn_ne_zero
 unfold circleParam; simpa only [id_eq, one_smul] using K

lemma isotopicToCircle_of_positive : IsotopicToCircle f := by
 let F := curry (radialInterpolation (centroid c f) Y)
 have k : F 1=circleParam := by ext x : 1; simp [F,radialInterpolation,logInterpolation,circleParam]
 refine ⟨circleParam, k ▸ (regularIsotopy (l := centroid c f) P h p y).curve 1 (by constructor<;> linarith), ?_, deriv_circleParam_ne_zero, range_circleParam, F, regularIsotopy P h p y, ?_, k⟩
 · unfold circleParam; fun_prop
 ext x : 1; simp [F, radialInterpolation, logInterpolation, y]

omit P p y h in
lemma isJordanCurve_conj {f} (C : IsJordanCurve f) : IsJordanCurve (conjCLE ∘ f) :=
 ⟨fun x => congrArg conjCLE (C.period x), conjCLE.continuous.comp C.cont,
     fun x y a b => conjCLE.injective.ne (C.injective_mod_period x y a b)⟩

omit p y h in
lemma isSimplePolygon_conj : IsSimplePolygon c (conjCLE ∘ f) := by
 refine ⟨isJordanCurve_conj P.1, ⟨fun k u q => ?_⟩, fun x y z e t l => ?_⟩
 · simp only [Function.comp_apply, P.2.1.affine_on_interval k u q, map_add, map_smul]
 simp only [Function.comp_apply, ←map_sub]
 intro r
 apply P.2.2 x y z e t l
 simp [cross] at *
 linarith

omit P p y h in
lemma isotopicToCircle_conj {f : PlaneCurve} (H : IsotopicToCircle f) :
    IsotopicToCircle (conjCLE ∘ f) := by
 obtain ⟨g, G, p, q, s, F, H, H0, H1⟩ := H
 refine ⟨conjCLE ∘ g, isJordanCurve_conj G, conjCLE.contDiff.comp p, fun x => ?_, ?_,
     fun t => conjCLE ∘ F t, ?_, H0 ▸ rfl, H1 ▸ rfl⟩
 · rw [show deriv _ _ = conjCLE (deriv g x) from ?_]
   · exact fun h => q x (conjCLE.injective (h.trans (map_zero conjCLE).symm))
   exact (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
       (p.differentiable (by simp) x).hasDerivAt).deriv
 · rw [range_comp, s]
   ext x; constructor
   · rintro ⟨z, h, rfl⟩
     convert mem_sphere_zero_iff_norm.mpr (?_ : ‖conjCLE z‖ = 1); simpa using mem_sphere_zero_iff_norm.mp h
   intro h; exact ⟨conjCLE x, by simp_all, by simp⟩
 refine ⟨(?_ : ContinuousOn (⇑conjCLE ∘ uncurry F) _) , fun x hx => isJordanCurve_conj
     (H.curve x hx), ?_⟩
 · exact conjCLE.continuous.comp_continuousOn H.cont
 intro t h s
 obtain ⟨N, U, p, q, ℓ, ε, k, m⟩ := H.positive_secants t h s
 exact ⟨N, U, p, q, ℓ ∘L conjCLE.symm.toContinuousLinearMap, ε, k, fun a l x u y v h => by
    change _ ≤ ℓ (conjCLE.symm (conjCLE _)) - ℓ (conjCLE.symm (conjCLE _)); rw [conjCLE.symm_apply_apply, conjCLE.symm_apply_apply]; exact m a l x u y v h⟩

end RadialIsotopy

theorem triangle_isotopicToCircle : TriangleIsotopy := by
 intro f c P
 cases lt_or_gt_of_ne (twiceArea_ne_zero P) with
 | inr h =>
    obtain ⟨Y, p, y⟩ := LogLift.exists_logLift P; exact RadialIsotopy.isotopicToCircle_of_positive P h p y
 | inl h =>
    have Q := RadialIsotopy.isSimplePolygon_conj P
    obtain ⟨Y, p, y⟩ := LogLift.exists_logLift Q
    have T : conjCLE ∘ (conjCLE ∘ f) = f := by ext x : 1; simp
    conv_rhs => skip
    nth_rw 1 [←T]
    refine RadialIsotopy.isotopicToCircle_conj (RadialIsotopy.isotopicToCircle_of_positive Q ?_ p y)
    dsimp [Centroid.twiceArea, comp]
    simp [Centroid.vertex, cross] at *; linarith

end

end OAI.Topology.Schoenflies.Triangles
