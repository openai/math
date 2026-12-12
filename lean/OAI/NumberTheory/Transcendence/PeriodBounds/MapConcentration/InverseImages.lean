module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.StableGerms
public import OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration.Concentration
import Mathlib.Topology.MetricSpace.Contracting
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly

/-!
# Harvesting inverse images

Apply Banach fixed point in a full unit disk. For comparison
OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.Transport (and references there) also uses this
Mathlib tool for polynomial systems (there univariate, whole ring).
Similar code.

Part of MapConcentration (map concentration). This adapts earlier OpenAI proofs using Lean and Mathlib.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration

open scoped MvPolynomialNorm
open MvPolynomial

open Budget Metric
open Real (exp)

variable {G ι : Type} [NormedField G] {B : Budget} {D : ℕ}

private theorem fixed [CompleteSpace G] [Fintype ι] (hD : (D : ℝ) ≤ B 1)
    (p : ι → MvPolynomial ι G)
    (hd : ∀ i, (p i).totalDegree ≤ D) (hp : ∀ i, B.OK (-2) (p i)) :
    ∃ x : ι → G, (∀ i, ‖x i‖ ≤ 1) ∧ ∀ i, eval x (p i) = x i := by
  let F (x : ι → G) i := eval x (p i)
  let S := closedBall (0 : ι → G) 1
  have mem {x} : x ∈ S ↔ ∀ i, ‖x i‖ ≤ 1 :=
    mem_closedBall_zero_iff.trans (pi_norm_le_iff_of_nonneg zero_le_one)
  have h : Set.MapsTo F S S := by
    intro x hx
    refine mem.mpr fun i => ?_
    exact (norm_eval_le (mem.mp hx) _).trans ((hp i).mono (by decide)).le_one
  have c : ContractingWith ⟨B (-1), (B.pos _).le⟩ (h.restrict F S S) := by
    refine ⟨(B.strict (by decide)).trans_eq B.zero, LipschitzWith.of_dist_le_mul ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change dist (F x) (F y) ≤ B (-1) * dist x y
    refine (dist_pi_le_iff (mul_nonneg (B.pos _).le dist_nonneg)).mpr fun i => ?_
    rw [dist_eq_norm]
    refine (norm_eval_sub_le_pow le_rfl (dist_nonneg (x := x) (y := y))
      (mem.mp hx) (mem.mp hy) (fun i => by rw [← dist_eq_norm]; exact dist_le_pi_dist ..)
      (hd i)).trans ?_
    rw [one_pow, mul_one]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul (hp i).le hD (by positivity) (B.pos _).le).trans_eq (B.add ..).symm)
      dist_nonneg
  obtain ⟨x, hx, he, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete h c
    (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  exact ⟨x, mem.mp hx, congrFun he⟩

variable {E : Type} [NormedField E] [Algebra E G]
  (iso : ∀ c : E, ‖algebraMap E G c‖ = ‖c‖)
include iso

private theorem eval_ok {p : MvPolynomial ι E} {t}
    (h : B.OK t p) {x : ι → G} (hx : ∀ i, ‖x i‖ ≤ 1) :
    B.OK t (aeval x p) :=
  h.of (norm_eval₂Hom_le (fun c => (iso c).le) hx _)

private theorem fill [Fintype ι] [CompleteSpace G] (pos : 1 ≤ D) (hD : (D : ℝ) ≤ B 1)
    {ε : E} (hl : B (-6) ≤ ‖ε‖) (hu : B.OK (-5) ε)
    (p : Option ι → MvPolynomial ι E)
    (hd : ∀ i, (p i).totalDegree ≤ D)
    (he : ∀ i, B.OK (-40) (p i - target ε i))
    {y : ι → G} (hy : ∀ i, ‖y i‖ ≤ 2) :
    ∃ x : ι → G, (∀ i, ‖x i‖ ≤ 1) ∧ aeval x (p none) ≠ 0 ∧
      ∀ i, aeval x (p (some i)) = y i * aeval x (p none) := by
  have den : B.OK (-4) (p none) := by
    rw [← sub_add_cancel (p none) (target ε none)]
    exact (he _).add hu.C
  let φ : MvPolynomial ι E →+* MvPolynomial ι G := map (algebraMap E G)
  let q (i) := C (y i) * φ (p none) - φ (p (some i) - X i)
  have qd (i) : (q i).totalDegree ≤ D := by
    have dm (f) : (φ f).totalDegree ≤ f.totalDegree :=
      OAI.NumberTheory.Transcendence.Exponential.Transport.SmallPoly.totalDegree_map_le ..
    refine (totalDegree_sub ..).trans (max_le
      ((deg_C_mul ..).trans ((dm _).trans (hd _)))
      ((dm _).trans ((totalDegree_sub ..).trans (max_le (hd _) ?_))))
    rwa [totalDegree_X]
  have qh (i) : B.OK (-2) (q i) := by
    have hy' : B.OK 1 (y i) := (hy i).trans B.two
    have n (f) : ‖φ f‖ ≤ ‖f‖ := (MvPolynomial.norm_map iso f).le
    exact (hy'.C.mul (den.of (n _))).sub ((he (some i)).of (n _))
  obtain ⟨x, hx, eq⟩ := fixed hD q qd qh
  refine ⟨x, hx, ?_, fun i => ?_⟩
  · intro bad
    have e : ‖aeval x (p none - C ε)‖ ≤ B (-40) := eval_ok iso (he none) hx
    rw [map_sub, bad, zero_sub, norm_neg, aeval_C, iso] at e
    exact (B.strict (by decide)).not_ge (hl.trans e)
  · have ev f : eval x (φ f) = aeval x f := eval_map ..
    specialize eq i
    unfold q at eq
    rw [map_sub, map_mul, eval_C, ev, ev, map_sub, aeval_X] at eq
    linear_combination -eq

variable {I : Type}
  {a : ι → E} {r : E} {z : I → ι → E} {τ : E}

private theorem apart [DecidableEq I] (hr : r ≠ 0)
    (hs : ∀ k, ∃ p : MvPolynomial ι E, ∀ l,
      B.OK (-80) (shift (z l) τ p - (if k = l then 1 else 0)))
    {x : I → ι → G} (hx : ∀ k i, ‖x k i‖ ≤ 1) :
    Function.Injective (fun k => point a r (point (z k) τ (x k))) := by
  intro k l e
  have ex : point (z k) τ (x k) = point (z l) τ (x l) := by
    funext i
    exact mul_left_cancel₀ ((map_ne_zero (algebraMap E G)).mpr hr)
      (add_left_cancel (congrFun e i))
  by_contra bad
  obtain ⟨p, hp⟩ := hs k
  have h := (eval_ok iso (hp l) (hx l)).sub (eval_ok iso (hp k) (hx k))
  rw [ite_eq_left rfl, ite_eq_right bad, sub_zero, map_sub, map_one, aeval_shift, aeval_shift,
    ex, sub_sub_cancel] at h
  have le := h.le
  rw [norm_one, ← B.zero] at le
  exact (B.strict (by decide)).not_ge le

variable [Fintype ι]

private theorem inside {z : ι → E} (hz : ∀ i, ‖z i‖ + ‖τ‖ ≤ 1)
    {x : ι → G} (hx : ∀ i, ‖x i‖ ≤ 1)
    {t : ℝ} (hr : ‖r‖ < exp (-t)) :
    point a r (point z τ x) ∈ ReturnBounds.omega (algebraMap E G ∘ a) t := by
  apply mem_ball.mpr
  apply lt_of_le_of_lt _ hr
  apply (dist_pi_le_iff (norm_nonneg _)).mpr
  intro i
  have h : ‖point z τ x i‖ ≤ 1 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul, iso, iso]
    exact (add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) (hx i))).trans (hz i)
  rw [dist_eq_norm, point, Function.comp_apply, add_sub_cancel_left, norm_mul, iso]
  exact mul_le_of_le_one_right (norm_nonneg _) h

public theorem harvest [Fintype I] [DecidableEq I] [CompleteSpace G]
    {d : ℕ} (s : Stable B a r d) (o : Orchard B a r d I)
    {t : ℝ} (hr : ‖r‖ < exp (-t)) :
    ∃ tree : Tree ι, tree.D = 6 * d ∧ (∀ i, B.OK 5000 (tree.f i)) ∧
      tree.Hits (ReturnBounds.omega (algebraMap E G ∘ a) t) (Fintype.card I) := by
  obtain ⟨z, τ, hz, sep, ε, hlo, hε, μ, f, hd, hf, he⟩ := o
  have pos : 0 < 6 * d := Nat.mul_pos (by decide) s.pos
  refine ⟨⟨_, pos, f, hd⟩, rfl, hf, fun y hy => ?_⟩
  let p j i := shift (z j) τ (C μ * zoom a r (f i))
  have pd j i : (p j i).totalDegree ≤ 6 * d :=
    (deg_shift ..).trans ((deg_C_mul ..).trans ((deg_zoom ..).trans (hd i)))
  choose x hx ne e using fun j =>
    fill iso pos s.size hlo hε (p j) (pd j) (fun i => he i j) hy
  let u j := point a r (point (z j) τ (x j))
  have rn := norm_pos_iff.mp ((B.pos _).trans_le s.low)
  have inj : Function.Injective u := apart iso rn sep hx
  let ind := (Fintype.equivFin I).symm
  refine ⟨u ∘ ind, inj.comp ind.injective, fun k => ?_⟩
  dsimp only [Function.comp_apply]
  generalize ind k = j
  have formula i : aeval (x j) (p j i) =
      algebraMap E G μ * aeval (u j) (f i) := by
    unfold p u
    rw [aeval_shift, map_mul, aeval_C, aeval_zoom]
  specialize ne j
  rw [formula, mul_ne_zero_iff] at ne
  refine ⟨inside iso (hz j) (hx j) hr, ne.2, fun i => mul_left_cancel₀ ne.1 ?_⟩
  rw [mul_left_comm _ (y i), ← formula, ← formula]
  exact e j i

end OAI.NumberTheory.Transcendence.PeriodBounds.MapConcentration
