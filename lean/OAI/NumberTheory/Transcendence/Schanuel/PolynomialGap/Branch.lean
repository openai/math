module

public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Gap
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Opening the sheet

From sufficiently near equations and sufficiently good gaps in a ball,
choose roots. Thanks to transfer they continue to have good gaps.
And as the ball-point varies, they are analytic: the roots are isolated
(and even if repeated, we can apply the implicit function theorem
to the right derivative).
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open OAI.NumberTheory.Transcendence.Arith Elim Real Metric Filter
open scoped Topology

namespace Branch
open Polynomial

variable {M d C : ℝ}

-- A possibly multiple root separated from others has a gap below on
-- the first nonvanishing derivative.
private lemma isolated_derivative {p : Polynomial ℂ} {z : ℂ}
    (lead : exp (-M) ≤ ‖p.leadingCoeff‖) (deg : p.natDegree ≤ d)
    (hC : 0 ≤ C)
    (far : ∀ w, p.eval w = 0 → z ≠ w → exp (-C) ≤ dist z w) :
    exp (-(M + d * C)) ≤ ‖(derivative^[p.rootMultiplicity z] p).eval z‖ := by
  let n := p.rootMultiplicity z
  let q := p /ₘ (X - Polynomial.C z) ^ n
  have ne : p ≠ 0 :=
    leadingCoeff_ne_zero.mp (norm_pos_iff.mp ((exp_pos _).trans_le lead))
  have fac : (X - Polynomial.C z) ^ n * q = p :=
    p.pow_mul_divByMonic_rootMultiplicity_eq z
  have mon := (monic_X_sub_C z).pow n
  have lc := congrArg leadingCoeff fac
  rw [leadingCoeff_mul, mon.leadingCoeff, one_mul] at lc
  rw [← lc] at lead
  have deg' : q.natDegree ≤ d := by
    unfold q
    rw [natDegree_divByMonic _ mon]
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans deg
  rw [eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  refine (isolated_eval (z := z) lead deg' hC ?_).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr (Nat.factorial_pos _)))
  intro w hw
  apply far
  · rw [← fac, eval_mul, hw, mul_zero]
  · rintro rfl
    exact eval_divByMonic_pow_rootMultiplicity_ne_zero _ ne hw

variable {κ : Type} [Fintype κ]

private noncomputable def jet (P : MvPolynomial (Option κ) ℤ) (n : ℕ) (v : (κ → ℂ) × ℂ) : ℂ :=
  (derivative^[n] (atTuple v.1 P)).eval v.2

variable {P : MvPolynomial (Option κ) ℤ} {y : (κ → ℂ) → ℂ} {a : κ → ℂ}

private lemma jet_analytic (v : (κ → ℂ) × ℂ) (n : ℕ) : AnalyticAt ℂ (jet P n) v := by
  have coeff (Q : MvPolynomial κ ℤ) :
      AnalyticAt ℂ (fun u : (κ → ℂ) × ℂ ↦ MvPolynomial.aeval u.1 Q) v := by
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    let p : (κ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact (p.analyticAt _).comp (show AnalyticAt ℂ Prod.fst v from analyticAt_fst)
  unfold jet
  simp_rw [atTuple_eq_map, iterate_derivative_map, eval_map, eval₂, Polynomial.sum]
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦ (coeff _).mul (analyticAt_snd.pow _)

open scoped ContDiff in
private lemma simple (n : ℕ) (cy : ContinuousAt y a)
    (eqn : ∀ᶠ b in 𝓝 a, jet P n (b,y b) = 0)
    (ne : jet P (n+1) (a,y a) ≠ 0) :
    AnalyticAt ℂ y a := by
  have h := jet_analytic (P := P) (a,y a) n
  have hd : HasDerivAt (fun z ↦ jet P n (a,z)) (jet P (n+1) (a,y a)) (y a) := by
    unfold jet
    rw [Function.iterate_succ_apply']
    exact Polynomial.hasDerivAt (derivative^[n] (atTuple a P)) (y a)
  have hi : (fderiv ℂ (jet P n) (a,y a) ∘L .inr ℂ (κ → ℂ) ℂ).IsInvertible := by
    rw [((h.differentiableAt.hasFDerivAt.comp (y a)
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) a (y a))).unique hd.hasFDerivAt)]
    exact ⟨ContinuousLinearEquiv.unitsEquivAut _ (Units.mk0 _ ne), rfl⟩
  have hc := h.contDiffAt (n := ω)
  have pn : (ω : ℕ∞ω) ≠ 0 := by simp
  refine (hc.contDiffAt_implicitFunction pn hi).analyticAt.congr ?_
  filter_upwards [(tendsto_id.prodMk_nhds cy).eventually
    (hc.eventually_apply_eq_iff_implicitFunction pn hi), eqn] with b iff eq
  exact iff.mp (eq.trans eqn.self_of_nhds.symm)

private lemma compact_branch {K : Set ℂ} (hK : IsCompact K)
    (root : ∀ᶠ b in 𝓝 a, y b ∈ K ∧ (atTuple b P).eval (y b) = 0)
    (uniq : ∀ w ∈ K, (atTuple a P).eval w = 0 → w = y a) :
    ContinuousAt y a := by
  apply _root_.tendsto_nhds.mpr
  intro s op hs
  have cont : Continuous (jet P 0) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (jet_analytic _ _).continuousAt
  have sub : ({a} : Set (κ → ℂ)) ×ˢ (K \ s) ⊆ {v | jet P 0 v ≠ 0} := by
    rintro ⟨_,w⟩ ⟨rfl,hk,ns⟩ eq
    exact ns (uniq w hk eq ▸ hs)
  obtain ⟨u,v,ou,_,hu,hv,nz⟩ := generalized_tube_lemma isCompact_singleton (hK.diff op)
    (isOpen_ne_fun cont continuous_const) sub
  filter_upwards [root, ou.mem_nhds (hu rfl)] with b r hb
  by_contra h
  exact @nz (b,y b) ⟨hb, hv ⟨r.1, h⟩⟩ r.2

variable {D : ℝ}

lemma coincide (g : Gate a D M d C 2) {r : ℝ} (hr : r + r < exp (-C))
    {x z w} (hz : Over a d z) (hw : Over a d w)
    (cz : dist z x ≤ r) (cw : dist w x ≤ r) : z = w := by
  by_contra ne
  exact hr.not_ge ((g.sep hz hw ne).trans ((dist_triangle_right z w x).trans (add_le_add cz cw)))

lemma analytic {x : ℂ} {r : ℝ}
    (ne : P ≠ 0) (f : Fits d P)
    (gates : ∀ᶠ b in 𝓝 a, Gate b D M d C 2)
    (hr : r + r < exp (-C))
    (root : ∀ᶠ b in 𝓝 a, dist (y b) x ≤ r ∧ (atTuple b P).eval (y b) = 0) :
    AnalyticAt ℂ y a := by
  have ga := gates.self_of_nhds
  have ra := root.self_of_nhds
  have cy : ContinuousAt y a :=
    compact_branch (isCompact_closedBall x r) root fun w cw rw ↦
      coincide ga hr ⟨P,ne,f,rw⟩ ⟨P,ne,f,ra.2⟩ cw ra.1

  let μ (b : κ → ℂ) := (atTuple b P).rootMultiplicity (y b)
  let lower := exp (-(M + d*C))
  have pos : 0 < lower := exp_pos _
  have zero (b) {i} (hi : i < μ b) : jet P i (b,y b) = 0 :=
    isRoot_iterate_derivative_of_lt_rootMultiplicity hi
  have low : ∀ᶠ b in 𝓝 a, lower ≤ ‖jet P (μ b) (b,y b)‖ := by
    filter_upwards [gates, root] with b g hb
    exact isolated_derivative (g.gap.leading ne (f.inc g.deg))
      ((Nat.cast_le.mpr (natDegree_atTuple b P)).trans f.deg)
      ((mul_nonneg (by positivity) (zero_le_one.trans g.m1)).trans g.loss)
      (fun w rw ↦ g.sep ⟨P,ne,f,hb.2⟩ ⟨P,ne,f,rw⟩)
  have small : ∀ᶠ b in 𝓝 a, ∀ i ∈ Finset.range (μ a), ‖jet P i (b,y b)‖ < lower := by
    rw [eventually_all_finset]
    intro i hi
    have h := ((jet_analytic (P := P) (a,y a) i).continuousAt.norm.tendsto.comp
      (tendsto_id.prodMk_nhds cy))
    exact h.eventually (gt_mem_nhds (by rwa [zero a (Finset.mem_range.mp hi), norm_zero]))

  have mpos : 0 < μ a := (rootMultiplicity_pos (ga.gap.spec_ne ne (f.inc ga.deg))).mpr ra.2
  refine simple (P := P) (μ a - 1) cy ?_ ?_
  · filter_upwards [small, low] with b s l
    have mle : μ a ≤ μ b := not_lt.mp fun h ↦ (s _ (Finset.mem_range.mpr h)).not_ge l
    exact zero b (by omega)
  · rw [Nat.sub_add_cancel mpos]
    exact norm_pos_iff.mp (pos.trans_le low.self_of_nhds)

end Branch

open MvPolynomial
variable {ι : Type} [Fintype ι] {m k H : ℕ} {x : ι → ℂ} {idx : Fin m → ι}

lemma open_sheet {D M ξ R r h : ℝ}
    (test : Test (x ∘ idx) r R (amp k (-(1-ξ))))
    (rpos : 0 < r)
    (rle : r ≤ exp (-amp k (1+ξ)))
    (sep : exp (-amp k (1+ξ)) + exp (-amp k (1+ξ)) < exp (-amp k (1-ξ)))
    (hd : h ≤ amp k ξ)
    (hh : h ≤ H)
    (pairs : ∀ A ∈ ball (x ∘ idx) r, Gate A D M (amp k ξ) (amp k (1-ξ)) 2)
    (full : ∀ A ∈ ball (x ∘ idx) r, Gate A D M (amp k ξ) (amp k (1-ξ)) (Nat.card ι))
    (approx : ∀ i, ∃ P, P ≠ 0 ∧ Fits h P ∧ ∀ A ∈ ball (x ∘ idx) r,
      ‖aeval (snoc A (x i)) P‖ < exp (-(M + amp k ξ * amp k (1+ξ)))) :
    ∃ w, OnSheet x idx k H ξ R r w := by
  choose P ne fits tiny using approx
  have seek (A) (ha : A ∈ ball (x ∘ idx) r) (i) :=
    (pairs A ha).gap.near (ne i) ((fits i).inc hd) (pairs A ha).deg amp_nonneg
      (tiny i A ha)
  choose! w root close using seek
  have over (A) (ha : A ∈ ball (x ∘ idx) r) (i) : Over A (amp k ξ) (w A i) :=
    ⟨_, ne i, (fits i).inc hd, root A ha i⟩
  refine ⟨w, rpos, ?_, ?_, ?_, ?_, ?_, test⟩
  · intro A ha
    refine AnalyticAt.pi (f := fun i A ↦ w A i) fun i ↦ ?_
    have nb := isOpen_ball.mem_nhds ha
    refine Branch.analytic (x := x i) (D := D) (M := M)
      (ne i) ((fits i).inc hd) ?_ sep ?_
    · filter_upwards [nb] with B hb using pairs B hb
    · filter_upwards [nb] with B hb using ⟨(close B hb i).le, root B hb i⟩
  · intro A ha; funext j
    have g := pairs A ha
    exact Branch.coincide g sep (over A ha (idx j)) (Over.base g.one j)
      (close A ha (idx j)).le
      ((dist_le_pi_dist A (x ∘ idx) j).trans ((mem_ball.mp ha).le.trans rle))
  · exact fun A ha ↦ (dist_pi_le_iff (exp_pos _).le).mpr fun i ↦ (close A ha i).le
  · intro i
    have fit := (fits i).inc hh
    refine ⟨_, Nat.cast_le.mp fit.deg, fit.coeff, ne i, fun A ha ↦ ?_⟩
    exact (eval_atTuple ..).symm.trans (root A ha i)
  · exact fun Q deg coeff A ha ↦ (full A ha).transfer (over A ha) ⟨deg,coeff⟩

/-! ## Transport to the ball

The gap is stable, as is very small value, because of very small radius.
-/

private lemma local_cap (a : ι → ℂ) :
    ∃ c : ℝ, ∀ d b, ∀ y ∈ ball a 1, ∀ P : MvPolynomial ι ℤ,
      IntMvSize d b P → ‖aeval y P‖ ≤ exp (c * d + b) := by
  let K := closedBall a 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have : Nonempty K := ⟨a, mem_closedBall_self zero_le_one⟩
  let v (i : ι) : C(K, ℂ) :=
    ⟨fun y ↦ y.val i, (continuous_apply i).comp continuous_subtype_val⟩
  have cast (n : ℤ) : ‖algebraMap ℤ C(K, ℂ) n‖ ≤ ‖n‖ := by
    simpa using norm_zsmul_le n (1 : C(K, ℂ))
  obtain ⟨c,_,h⟩ := norm_aeval_le cast v
  refine ⟨c, fun d b y hy P f ↦ ?_⟩
  let z : K := ⟨y,ball_subset_closedBall hy⟩
  have e : (ContinuousMap.evalAlgHom ℤ ℂ z).comp (aeval v) = aeval y :=
    comp_aeval ..
  rw [← e]
  exact ((aeval v P).norm_coe_le_norm z).trans (h f.deg f.coeff)

noncomputable def radius (k : ℕ) (ξ : ℝ) := exp (-amp k (1 + 4*ξ))

variable {s ξ : ℝ}

lemma radius_le : radius k ξ ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr amp_nonneg)

private lemma twice_exp {A B} (h : A + 1 ≤ B) : exp A + exp A < exp B := by
  apply lt_of_lt_of_le _ (exp_le_exp.mpr h)
  rw [exp_add, ← mul_two]
  exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]) (exp_pos _)

private lemma transport (a : ι → ℂ)
    (hs : 0 < s) (little : s < 1/10) (hξ : 0 < ξ) :
    ∀ᶠ k in atTop, ∀ y ∈ ball a (radius k ξ), ∀ P, Fits (amp k s) P →
      ‖aeval y P‖ ≤ exp (2 * amp k (1-s)) ∧
      dist (aeval y P) (aeval a P) ≤ exp (-amp k (1 + 3*ξ)) := by
  obtain ⟨c,hc⟩ := local_cap a
  filter_upwards [
    amp_large 1 (1-s) (by linarith), amp_lt (c+1) s (1-s) (by linarith),
    amp_lt 4 (1-s) (1+4*ξ) (by linarith),
    amp_lt 2 (1+3*ξ) (1+4*ξ) (by linarith)]
    with k big cc loss speed y hy P f
  rw [add_mul, one_mul] at cc
  have bound z (hz : z ∈ ball a 1) :=
    (hc _ _ _ hz _ f).trans (exp_le_exp.mpr cc.le)
  have hd : DifferentiableOn ℂ (fun z ↦ aeval z P) (ball a 1) := by
    intro z _
    apply DifferentiableAt.differentiableWithinAt
    apply AnalyticAt.differentiableAt
    apply AnalyticAt.aeval_mvPolynomial
    intro i
    let p : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact p.analyticAt _
  have y1 := ball_subset_ball radius_le hy
  refine ⟨(bound y y1).trans (exp_le_exp.mpr (by linarith only [big])), ?_⟩
  refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (R₂ := exp (2 * amp k (1-s))) hd ?maps y1).trans ?error
  case error =>
    rw [div_one]
    refine (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le (exp_pos _).le).trans ?_
    rw [radius, ← exp_add, exp_le_exp]
    linarith only [loss, speed]
  case maps =>
    intro z hz
    exact mem_closedBall.mpr ((dist_le_norm_add_norm ..).trans
      ((add_le_add (bound z hz) (bound a (mem_ball_self zero_lt_one))).trans
        (twice_exp (by linarith only [big])).le))

private lemma gates {a : ι → ℂ} (h : RecurrentGap a s)
    (hξ : 0 < ξ) (less : ξ < s) (n : ℕ) (cost_le : ξ * cost n ≤ s) :
    ∀ᶠ k in atTop, Gap a (amp k s) (amp k (1-s)) →
      ∀ y ∈ ball a (radius k ξ),
        Gate y (amp k s) (2 * amp k (1-s)) (amp k ξ) (amp k (1-ξ)) n := by
  have little := h.small
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1 (1-s) (by linarith),
    amp_lt 2 (1-s) (1+3*ξ) (by linarith),
    amp_large (Nat.card ι + n + 2) ξ hξ,
    amp_lt (3^(n+1)*2) (1-s) (1-ξ) (by linarith),
    transport a h.pos little hξ]
    with k hk big more size loss tr gap y hy
  rw [mul_assoc] at loss
  refine ⟨?_, fun _ f ↦ (tr y hy _ f).1, by linarith only [big], size,
    by rw [amp_pow]; exact amp_mono hk cost_le, loss.le⟩
  intro P ne f
  have diff := (tr y hy _ f).2.trans (exp_le_exp.mpr (neg_le_neg more.le))
  have twice := twice_exp (show -(2 * amp k (1-s)) + 1 ≤ -amp k (1-s) by linarith only [big])
  have norm := norm_sub_norm_le (aeval a P) (aeval y P)
  rw [← dist_eq_norm, dist_comm] at norm
  linarith only [diff, twice, norm, gap ne f]

private lemma equations (h : MaximalGap x idx s)
    (hξ : 0 < ξ) (less : ξ < s) {t : ℝ} (ht : 0 < t) (tξ : t ≤ ξ) :
    ∀ᶠ k in atTop, ∀ i, ∃ P, P ≠ 0 ∧ Fits (amp k t) P ∧
      ∀ A ∈ ball (x ∘ idx) (radius k ξ),
        ‖aeval (snoc A (x i)) P‖ < exp (-(2 * amp k (1-s) + amp k ξ * amp k (1+ξ))) := by
  rw [eventually_all]
  intro i
  have little := h.small
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large 1 (1-s) (by linarith),
    amp_lt 6 (1-s) (1+3*ξ) (by linarith),
    amp_lt 2 (ξ + (1+ξ)) (1+3*ξ) (by linarith),
    transport (snoc (x ∘ idx) (x i)) h.pos little hξ,
    h.approx i t ht (by linarith)]
    with k hk big cost speedy tr v
  obtain ⟨P, ne, f, tiny⟩ := v
  refine ⟨P, ne, f, fun A ha ↦ ?_⟩
  have hy : snoc A (x i) ∈ ball (snoc (x ∘ idx) (x i)) (radius k ξ) := by
    have p : 0 < radius k ξ := exp_pos _
    refine (dist_pi_lt_iff p).mpr ?_
    rintro (_|j)
    · exact (dist_self _).trans_lt p
    · exact (dist_pi_lt_iff p).mp (mem_ball.mp ha) j
  have diff := (tr _ hy _ (f.inc (amp_mono hk (tξ.trans less.le)))).2
  have tiny' := tiny.le.trans (exp_le_exp.mpr (neg_le_neg
    (amp_mono hk (show 1+3*ξ ≤ 3 by linarith only [less, little]))))
  rw [amp_mul hk, ← dist_zero_right]
  rw [← dist_zero_right] at tiny'
  exact ((dist_triangle ..).trans (add_le_add diff tiny')).trans_lt
    (twice_exp (by linarith only [cost, speedy, big]))

/-- The remaining weighted test estimate still to prove. -/
def Reaches (a : Fin m → ℂ) (s R : ℝ) : Prop :=
  ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
    Gap a (amp k s) (amp k (1-s)) → Test a (radius k ξ) R (amp k (-(1-ξ)))

private lemma cost_ev (n : ℕ) (h : 0 < s) :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ * cost n ≤ s :=
  (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_id.mul_const (cost n : ℝ))).eventually
      (ge_mem_nhds (by simpa))

lemma MaximalGap.family (h : MaximalGap x idx s) {R : ℝ} (hR : 1 ≤ R)
    (test : Reaches (x ∘ idx) s R) : Nonempty (Family x idx) := by
  unfold Reaches at test
  obtain ⟨ξ, ⟨hξ,less⟩, c, c', v⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.pos)).and
      ((cost_ev 2 h.pos).and ((cost_ev (Nat.card ι) h.pos).and test))).exists
  have little := h.small
  let τ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have seek (n : ℕ) : ∃ k H w, n+2 ≤ k ∧ 1 ≤ H ∧ (H : ℕ) ≤ amp k (τ n) ∧
      OnSheet x idx k H ξ R (radius k ξ) w := by
    let t := min (τ n / 2) ξ
    have tp : 0 < τ n := by unfold τ; positivity
    have tτ : t < τ n := lt_of_le_of_lt (min_le_left ..) (by linarith only [tp])
    have tξ : t ≤ ξ := min_le_right ..
    have ht : 0 < t := lt_min (by positivity) hξ
    refine (show ∃ᶠ k in atTop, _ from ?_).exists
    apply h.freq.mp
    filter_upwards [
      v, gates h.toRecurrentGap hξ less 2 c,
      gates h.toRecurrentGap hξ less _ c', equations h hξ less ht tξ,
      amp_exp_lt (1-ξ) (1+ξ) (by linarith) (by linarith),
      amp_large 1 t ht, amp_lt 2 t (τ n) tτ,
      eventually_ge_atTop (n+2)] with k test g g' eq sep big lt hk gap
    have one : 1 ≤ k := by omega
    have rl : radius k ξ ≤ exp (-amp k (1+ξ)) :=
      exp_le_exp.mpr (neg_le_neg (amp_mono one (by linarith only [hξ])))
    obtain ⟨w, hw⟩ := open_sheet (test gap) (exp_pos _) rl sep (amp_mono one tξ)
      (Nat.le_ceil _) (g gap) (g' gap) eq
    refine ⟨_, w, hk, Nat.one_le_cast.mp (big.trans (Nat.le_ceil _)), ?_, hw⟩
    exact (Nat.ceil_lt_add_one amp_nonneg).le.trans (by linarith only [lt, big])
  choose k H w hk hH small sheet using seek
  have large (n) : 2 ≤ k n := (Nat.le_add_left _ _).trans (hk n)
  refine ⟨h.toRecurrentGap.indep, ξ, ⟨hξ,by linarith⟩, R, hR, k, large, ?_,
    H, hH, ?_, _, w, sheet⟩
  · exact tendsto_atTop_mono (fun n ↦ (Nat.le_add_right _ _).trans (hk n)) tendsto_id
  · intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds hε)] with n hn using
      (small n).trans (amp_mono (one_le_two.trans (large n)) hn)

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap
