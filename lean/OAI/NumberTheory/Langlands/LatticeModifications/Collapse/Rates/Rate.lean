module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Transport
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Line
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Euler.Chain
import OAI.NumberTheory.Langlands.MassBasic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Module

/-!
# Rate theorem

Induction on bound certificates, spending directions by vertical
transport with threshold. At depth `dep` with current magnitude `m`
the total remaining magnitude budget is `(m+1)*2^dep-1`, and the
effective radius in the rate estimate is the current radius divided
by `2^dep`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
open Lab Euler _root_.Filter Topology
open scoped NNRat
variable {C : TriCat} {ι : Type} {L : Lab ι} {P : L.Chart C}
  {z : ι → ℂ} {D : ℕ}
open MvPolynomial
variable {free : Set (ι → ℝ)} {x : ι → ℂ} {r m K c : ℝ} {j dep : ℕ}

/-! ## Symbol estimate by repeated Cauchy inequality -/

private lemma sphere_fits {y u : ι → ℝ} (hu : L.Fits (r • u) y)
    (hp : 0 < r) (a : ℂ) (ha : ‖a‖ ≤ r) : L.FitsC (a • rc u) y := by
  have u' : L.Fits u (r⁻¹ • y) := by
    simpa [smul_smul, hp.ne'] using hu.smul (inv_nonneg.mpr hp.le)
  simpa [smul_smul, hp.ne'] using u'.rc_smul ha

private lemma symbol [Finite ι] (p : MvPolynomial ι ℂ) {y : ι → ℝ}
    (kn : 0 ≤ K) (rp : 0 < r) (hf : ∀ u ∈ free, L.Fits (r • u) y)
    {A} (cost : Cost free j A c)
    (bound : ∀ w, L.FitsC (w - x) ((j : ℝ) • y) → ‖eval w p‖ ≤ K) :
    ‖eval x (diff A p)‖ ≤ c * K / r^j := by
  induction cost generalizing x with
  | zero => simp
  | one =>
    simpa using bound x (by simpa using L.nn_zero.fitsC_zero)
  | add _ _ h g =>
    rw [add_mul, add_div, map_add, LinearMap.add_apply, map_add]
    exact (norm_add_le ..).trans (add_le_add (h bound) (g bound))
  | smul _ z h =>
    rw [map_smul, LinearMap.smul_apply, eval_smul, norm_smul, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h bound) (norm_nonneg z)
  | mono _ le h => exact (h bound).trans (by gcongr)
  | @step j A c _ u mem ih =>
    let g := line x (rc u) (diff A p)
    have e := (g.hasDerivAt 0).deriv
    unfold g at e
    rw [derivative_line, eval_line, zero_smul, add_zero] at e
    rw [pow_succ, ← div_div, diff_mul, ← e]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp
      g.differentiable.diffContOnCl
    intro a ha
    rw [Metric.mem_sphere, dist_zero_right] at ha
    rw [eval_line]
    apply ih
    intro w hw
    apply bound
    have h := hw.add (sphere_fits (hf u mem) rp a ha.le)
    rw [← sub_sub, sub_add_cancel] at h
    rwa [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private structure Leaf (D j : ℕ) (c cap K : ℝ) : Prop where
  nn : 0 ≤ K
  bound {C : TriCat} {ι : Type} [Finite ι] {L : Lab ι} {P : L.Chart C}
    (b : P.Bench D) {dep : ℕ} {m : ℝ} (mn : 0 ≤ m) (budget : (m+1)*2^dep ≤ cap)
    {x z : ι → ℂ} (hz : z ∈ L.tube) (hx : L.FitsC (x+z) (m • im z))
    {r : ℝ} (rp : 0 < r) {free A} (cost : Cost free j A c)
    (hf : ∀ u ∈ free, L.Fits (r • u) (im z)) (X : C) :
    ‖eval x (diff A (P.χ X))‖ ≤ (K * (2^dep)^j / r^j) * (P.price z).mass X

private lemma leaf [Price.InitialAPI] (D j : ℕ) (c : ℝ) {cap : ℝ} (cp : 0 < cap) :
    ∃ K, Leaf D j c cap K := by
  obtain ⟨M, mp, est⟩ := norm_line D (show 0 < (j:ℝ)+cap by positivity)
  let K := Poly.cost D 1 * M
  have kp : 0 < K := mul_pos (Poly.cost_pos ..) mp
  refine ⟨|c| * K, by positivity, ?_⟩
  intro C ι _ L P b dep m mn budget x z hz hx r rp free A cost hf X
  have mass := (P.price z).mass_nonneg X
  have scale : (1:ℝ) ≤ 2^dep := one_le_pow₀ (by norm_num)
  have mc : m ≤ cap := by
    calc
      m ≤ m*2^dep := le_mul_of_one_le_right mn scale
      _ ≤ _ := le_trans (by gcongr; linarith) budget
  refine (symbol (P.χ X) (K := K * (P.price z).mass X)
    (by positivity) rp hf cost ?_).trans ?_
  · intro w hw
    have hw' := hw.add (hx.mono ((mem_tube.mp hz).nn.le_smul mc))
    rw [← add_assoc, sub_add_cancel, ← add_smul] at hw'
    have ev : eval w (P.χ X) = (P.line z (-(w+z)) X).eval 1 := by
      rw [Chart.line, eval_line, one_smul, neg_neg, add_comm w, neg_add_cancel_left]
    rw [ev]
    refine (Poly.norm_eval (b.degree_line ..) (R := 1) (by simp)).trans ?_
    unfold K
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (est b hz hw'.neg X) (Poly.cost_pos ..).le
  · rw [div_mul_eq_mul_div, ← mul_assoc c]
    have g : c*K ≤ |c| * K*(2^dep)^j :=
      (mul_le_mul_of_nonneg_right (le_abs_self c) kp.le).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ scale))
    gcongr

/-! ## Spending -/

private lemma reposition (mn : 0 ≤ m) (hz : z ∈ L.tube) (hx : L.FitsC (x+z) (m • im z))
    {q} (hq : L.Le (r • q) (im z)) (rp : 0 < r) {t} (ht : t ∈ Set.Icc 0 (r/2)) :
    let w := z-t • ic q
    w ∈ L.tube ∧
    L.FitsC (x+w) ((2*m+1) • im w) ∧
    L.Fits (t • q) (im w) ∧
    (∀ u, L.Le (r • u) (im z) → L.Le ((r/2) • u) (im w)) ∧
    (∀ u, L.Fits (r • u) (im z) → L.Fits ((r/2) • u) (im w)) := by
  intro w
  have pos := mem_tube.mp hz
  have eq : im w = im z - t • q := by simp [w]
  have small : L.Le (t • q) ((1/2:ℝ) • im z) := by
    have h := hq.smul (div_nonneg ht.1 rp.le)
    rw [smul_smul, div_mul_cancel₀ _ rp.ne'] at h
    exact h.trans (pos.nn.le_smul ((div_le_iff₀ rp).mpr (by linarith [ht.2])))
  have half : L.Le ((1/2:ℝ) • im z) (im w) := by
    rw [le_iff, eq, show im z - t • q - (1/2:ℝ) • im z =
      (1/2:ℝ) • im z - t • q by module]
    exact small.nn_sub
  have fits : L.Fits (t • q) (im w) := by
    refine ⟨small.trans half, ?_⟩
    rw [le_iff, eq, sub_neg_eq_add, sub_add_cancel]
    exact pos.nn
  refine ⟨(pos.smul (by norm_num)).mono half, ?_, fits, ?_, ?_⟩
  · have h := half.smul (show 0 ≤ 2*m by positivity)
    rw [smul_smul, show 2*m*(1/2) = m by ring] at h
    rw [show x+w = x+z - ic (t • q) by rw [map_smul, add_sub_assoc],
      add_smul, one_smul]
    exact (hx.mono h).sub fits.to_ic
  · intro u hu
    rw [show r/2 = 1/2*r by ring, mul_smul]
    exact (hu.smul (by norm_num)).trans half
  · intro u hu
    rw [show r/2 = 1/2*r by ring, mul_smul]
    exact (hu.smul (by norm_num)).mono half

variable {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
  {A : Action C E} {v : E → ι → ℝ}
variable [Finite ι] [Price.InitialAPI]
  {Q : C → MvPolynomial ι ℂ} {pay : Set E} {support : List E} {cap : ℝ}

private lemma certificate (b : P.Bench D) (slide : Slide A P v) (rate : Leaf D j c cap K)
    (cert : CanBound A.liftId.Supported v P.χ Q j c pay support free dep)
    (add : C.AddOn (Joint A.liftId.Supported support) (fun X => eval x (Q X)))
    (mn : 0 ≤ m) (budget : (m+1)*2^dep ≤ cap) (rp : 0 < r)
    (hz : z ∈ L.tube) (hx : L.FitsC (x+z) (m • im z))
    (hf : ∀ u ∈ free, L.Fits (r • u) (im z))
    (hp : ∀ d ∈ pay, L.Le (r • v d) (im z)) :
    A.liftId.Tiny (P.price z) support (fun X => eval x (Q X)) (K * (2^dep)^j / r^j) := by
  have kn := rate.nn
  induction cert generalizing m r z with
  | leaf cost eq =>
    refine Lift.tiny_of_bound fun X hX => ?_
    rw [eq X hX]
    exact rate.bound b mn budget hz hx rp cost hf X
  | cover dom _ _ left right =>
    exact (lens A _).tiny_cover (cheap b slide hz) add (by positivity) dom
      (left (add.mono (fun _ h => h.2)) mn budget rp hz hx hf hp)
      (right (add.mono (fun _ h => h.2)) mn budget rp hz hx hf hp)
  | @spend support free dep d hd _ _ overlap paid =>
    have mn' : 0 ≤ 2*m+1 := by positivity
    have rp' : 0 < r/2 := by positivity
    have budget' : (2*m+1+1)*2^dep ≤ cap := by
      rw [pow_succ] at budget
      linear_combination budget
    have geo := fun t (ht : t ∈ Set.Icc 0 (r/2)) =>
      reposition mn hz hx (hp d hd) rp ht
    rw [show K * (2^(dep+1))^j / r^j = K * (2^dep)^j / (r/2)^j by
      rw [pow_succ, div_pow, mul_pow, div_div_eq_mul_div]; ring]
    refine transport b slide rp'.le (by positivity) (v d) (fun t ht => (geo t ht).1)
      add (.inl ⟨d, rfl, ?_⟩) ?_
    · intro t ht
      obtain ⟨hw, hx', -, le, fits⟩ := geo t ht
      exact overlap (add.mono fun _ h => h.2) mn' budget' rp' hw hx'
        (fun u hu => fits _ (hf _ hu)) (fun e he => le _ (hp _ he))
    · obtain ⟨hw, hx', hi, le, fits⟩ := geo _ ⟨rp'.le, le_rfl⟩
      apply paid add mn' budget' rp' hw hx' _ (fun e he => le _ (hp _ he))
      rintro _ (rfl|h)
      · exact hi
      · exact fits _ (hf _ h)

/-! ## Closing up -/

omit [Finite ι] [Price.InitialAPI] in
private lemma closed_pass (b : P.Bench D) (hz : z ∈ L.ctube)
    (mn : 0 ≤ m) (hx : L.FitsC (x+z) (m • im z)) {X : C} {a : ℝ}
    (h : ∀ w ∈ L.tube, L.Le (im z) (im w) → L.FitsC (x+w) ((m+1) • im w) →
      a ≤ K * (P.price w).mass X) :
    a ≤ K * (P.fare z X).m := by
  let y := im L.base
  have yp : L.Pos y := L.base_mem
  have icp : ic y ∈ L.tube := by simpa [mem_tube] using yp
  apply ge_of_tendsto ((((Fare.continuous_m.tendsto _).comp (b.tendsto_fare hz X)).comp
    (tendsto_lift hz icp)).const_mul K)
  filter_upwards [eventually_mem_nhdsWithin] with t tp
  let w := z+t • ic y
  have eq : im w = im z + t • y := by simp [w]
  have pos := yp.smul tp
  have hw : w ∈ L.tube := by rw [mem_tube, eq]; exact NN.add_pos hz pos
  have zw : L.Le (im z) (im w) := by rw [le_iff, eq, add_sub_cancel_left]; exact pos.nn
  have yw : L.Le (t • y) (im w) := by rw [le_iff, eq, add_sub_cancel_right]; exact hz
  apply h w hw zw
  rw [show x+w = x+z + ic (t • y) by rw [map_smul, add_assoc], add_smul, one_smul]
  exact (hx.mono (zw.smul mn)).add ((pos.nn.fits.mono yw).to_ic)

public theorem rate_proof : RateTheorem := by
  constructor
  intro D j c dep m
  obtain ⟨K, rate⟩ := leaf D j c (show 0 < (|m|+2)*2^dep by positivity)
  have kn := rate.nn
  have budget : (m+1+1)*2^dep ≤ (|m|+2)*2^dep :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self m]) (by positivity)
  refine ⟨K * (2^dep)^j, by positivity, ?_, ?_⟩
  · intro C ι _ L P b x z r free A cost hz mn rp hf hx X
    apply closed_pass b hz mn hx
    intro w hw le fits
    exact rate.bound b (by positivity) budget hw fits rp cost (fun y h => (hf y h).mono le) X
  · intro C ι E _ _ _ L P A v b slide x z r free pay top Q flat add cert hz mn rp hf hp hx X hX
    have add' : C.AddOn (A.liftId.Supported top) (fun X => eval x (Q X)) := by
      intro _ _ _ a b c t
      dsimp only
      rw [add a b c t, map_add]
    apply closed_pass b hz mn hx
    intro w hw le fits
    have tin := certificate b slide rate cert (add'.mono (fun _ h => h.1))
      (by positivity) budget rp hw fits (fun u h => (hf u h).mono le)
      (fun d h => (hp d h).trans le)
    exact (lens A (P.price w)).tiny_flat add' (fun p _ _ h => (flat w hw p).low h)
      (by positivity) tin hX

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
