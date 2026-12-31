module

public import OAI.NumberTheory.Langlands.Price.Speed
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Speed estimates: phases
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open Filter Set Topology CategoryTheory Limits
open scoped Real

/-- Interval propagation in local neighborhoods. -/
public lemma march {a b : ℝ} (ab : a ≤ b) (p : ℝ → Prop) (start : p a)
    (go : ∀ x ∈ Icc a b, ∃ s ∈ 𝓝[Icc a b] x,
      ∀ y z, y ≤ z → Icc y z ⊆ s → p y → p z) :
    p b := by
  let S := {y ∈ Icc a b | p y}
  have aS : a ∈ S := ⟨left_mem_Icc.mpr ab,start⟩
  have u : IsLUB S (sSup S) := isLUB_csSup ⟨_,aS⟩ ⟨b,fun _ i => i.1.2⟩
  have xb : sSup S ≤ b := u.2 (fun _ i => i.1.2)
  obtain ⟨s,m,g⟩ := go _ ⟨u.1 aS,xb⟩
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhdsWithin_iff.mp m
  obtain ⟨y,ys,l⟩ := u.exists_between (sub_lt_self (sSup S) rp)
  let z := min b (sSup S + r/2)
  have xz : sSup S ≤ z := le_min xb (by linarith)
  have yz := (u.1 ys).trans xz
  have zp : p z := by
    refine g y z yz (fun t ht => sub ⟨?_, ys.1.1.trans ht.1, ht.2.trans (min_le_left ..)⟩)
      ys.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [ht.1]
    · linarith [show t ≤ _ from ht.2.trans (min_le_right ..)]
  rcases le_total b (sSup S + r/2) with bz|bz
  · simpa [z,bz] using zp
  have zx := u.1 (show z ∈ S from ⟨⟨ys.1.1.trans yz,min_le_left ..⟩,zp⟩)
  rw [show z = _ from min_eq_right bz] at zx
  linarith

variable {C : TriCat.{0}}

/-- One-sided displacement. -/
@[expose] public def UpperLoss (p q : Price C) (d : ℝ) : Prop :=
  ∀ ⦃a X⦄, p.Low a X → q.Low (a+d) X

namespace UpperLoss

variable {p q r : Price C} {a d e : ℝ} {X : C}

public lemma high (h : p.UpperLoss q d) (x : q.High a X) : p.High (a-d) X :=
  high_imp_iff_low_imp.mpr (fun _ l => by simpa using h l) _ x

public lemma mono (h : p.UpperLoss q d) (le : d ≤ e) : p.UpperLoss q e :=
  fun _ _ x => q.low_mono (h x) (by linarith)

public lemma trans (h : p.UpperLoss q d) (k : q.UpperLoss r e) : p.UpperLoss r (d+e) :=
  fun _ _ x => by simpa [add_assoc] using k (h x)

public lemma limit (h : ∀ e > d, p.UpperLoss q e) : p.UpperLoss q d :=
  fun a _ x => q.low_of_forall fun b hb => by simpa using h (b-a) (by linarith) x

end UpperLoss

variable {P : ℂ → Price C}

@[expose] public def pace (P : ℂ → Price C) (z : ℂ) : ℝ :=
  (P z).best (fun X => ‖jet P z X‖)

variable {z : ℂ} in
public lemma Germ.paceContinuous (h : Germ P z) : ContinuousAt (pace P) z :=
  tendsto_best h.continuousAt h.bddJet.expense
    (h.eventually.mono fun _ k => k.bddJet.expense)
    (fun _ e => (h.jetUniform e).mono fun _ n X =>
      (abs_norm_sub_norm_le ..).trans (n X))

namespace Flight

variable {a b t u d ε K : ℝ} {z z' : ℝ → ℂ} {f g : ℝ → ℝ}

private lemma local_phase
    (h : Germ P (z t)) (zt : HasDerivAt z (z' t) t)
    (dt : HasDerivAt f (g t) t)
    (vel : ∀ v ∈ velocities P (z t), (z' t * v).im ≤ g t - ε)
    (k : |g t| + ‖z' t‖ * pace P (z t) ≤ K) (kp : 0 ≤ K)
    (dp : 0 ≤ d) (de : 2 * π * d * K ≤ ε)
    {X : C} (x : (P (z t)).Icc (f t / π - d) (f t / π + d) X) (nz : ¬ IsZero X) :
    ∃ r ≤ 0, HasDerivAt (fun s => turnIm (f s / π) ((P (z s)).Z X)) r t := by
  let c : ℂ := -(g t : ℂ) * Complex.I
  let p := P (z t)
  let W Y := c * p.Z Y + z' t * jet P (z t) Y

  have r : HasDerivAt (fun s => ray (-(f s/π))) (ray (-(f t/π))*c) t := by
    simp only [ray, mul_neg, mul_div_cancel₀ _ Real.pi_ne_zero]
    simpa only [Complex.ofReal_neg,Pi.neg_apply, c] using! (dt.neg.ofReal_comp.mul_const Complex.I).cexp
  have der : HasDerivAt (fun s => turnIm (f s / π) ((P (z s)).Z X))
      (turnIm (f t/π) (W X)) t := by
    have hh := r.mul ((h.hasDeriv X).scomp t zt)
    rw [show ray _ * c * _ + _ = ray (-(f t/π)) * W X from ?_] at hh
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hh
    · simp only [W,p,smul_eq_mul,Function.comp_apply]; ring
  refine ⟨_,?_,der⟩
  have b : ∀ Y, ‖W Y‖ ≤ K * p.mass Y := by
    apply h.disk.mpr
    intro v w
    refine (norm_add_le ..).trans (le_trans ?_ k)
    simp only [c,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
    gcongr
    exact h.disk'.mp h.bddJet.expense.le v w
  have m := (P (z t)).mass_pos_iff.mpr nz
  obtain ⟨v,w,e⟩ := Germ.tangentVelocity m
  have l : (p.tangent W X).im ≤ -ε * p.mass X := by
    rw [h.tangentCombo, e, mul_comm _ v, ← mul_assoc, ← add_mul, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.add_im]
    apply mul_le_mul_of_nonneg_right _ m.le
    have : c.im = -g t := by simp [c]
    linarith [vel v w]

  have cov : -(2*π*d*(K*p.mass X)) ≤ (p.tangent W X).im - turnIm (f t/π) (W X) :=
    (abs_le.mp ((Complex.abs_im_le_norm _).trans
      ((h.bddCombo c (z' t)).norm_tangent_sub_le kp b dp x))).1
  linarith only [l, cov, mul_le_mul_of_nonneg_right de (p.mass_nonneg X)]

private lemma phase_move (h : Flight P a b z z')
    (df : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (cg : ContinuousOn g (Icc a b))
    (e : 0 < ε)
    (vel : ∀ t ∈ Icc a b, ∀ v ∈ velocities P (z t), (z' t * v).im ≤ g t - ε)
    {X : C} (x : (P (z a)).Low (f a/π) X) :
    (P (z b)).Low (f b/π) X := by
  have c : ContinuousOn (fun t => |g t| + ‖z' t‖ * pace P (z t)) (Icc a b) :=
    cg.abs.add (h.cont.norm.mul (fun t ht =>
      ((h.germ t ht).paceContinuous.comp (h.der t ht).continuousAt).continuousWithinAt))
  obtain ⟨k,M⟩ := (isCompact_Icc.image_of_continuousOn c).bddAbove
  let K := |k| + 1
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨d,dp,ds,de⟩ : ∃ d, 0 < d ∧ d < 1 ∧ 2 * π * d * K ≤ ε := by
    obtain ⟨d,dp,l⟩ := exists_between (show 0 < min 1 ((ε / K) / (2*π)) by positivity)
    rw [lt_min_iff, lt_div_iff₀' (by positivity), lt_div_iff₀ kp] at l
    exact ⟨_,dp,l.1,l.2.le⟩
  apply march h.le (fun t => (P (z t)).Low (f t / π) X) x
  intro t ht
  have q : 0 < d/4 := by positivity
  refine ⟨{s | s ∈ Icc a b ∧ (P (z t)).Close (P (z s)) (d/4) ∧
      dist (f s/π) (f t/π) < d/4},
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (inter_mem
      ((h.continuousAt ht).tendsto.eventually ((P (z t)).eventually_close q))
      (((df t ht).continuousAt.div_const _).tendsto (Metric.ball_mem_nhds _ q)))),?_⟩
  intro l r lr sub
  have L := (left_mem_Icc.mpr lr)
  have R := (right_mem_Icc.mpr lr)
  have disp {s u} (i : s ∈ Icc l r) (j : u ∈ Icc l r) :
      (P (z s)).Disp (P (z u)) (d/2) :=
    ((sub i).2.1.disp.symm.trans (sub j).2.1.disp).mono (by linarith)
  have err {s u} (i : s ∈ Icc l r) (j : u ∈ Icc l r) : f s/π - f u/π < d/2 := by
    have := (dist_triangle_right ..).trans_lt (add_lt_add (sub i).2.2 (sub j).2.2)
    rw [Real.dist_eq, abs_lt] at this
    linarith
  refine high_imp_iff_low_imp.mp (fun Y => (disp R L).compare_high (by linarith [err R L]) ?_) _
  intro Y high low
  by_contra nz
  have narrow {s} (i : s ∈ Icc l r) : (P (z s)).Ioc (f s/π-d) (f s/π+d) Y :=
    ⟨(P _).high_mono ((disp R i).high high) (by linarith [err i R]),
     (P _).low_mono ((disp L i).low low) (by linarith [err L i])⟩
  apply ((P _).turnIm_pos (by linarith) ⟨high, (narrow R).2⟩ nz).not_ge
  refine LE.le.trans ?_ ((P _).turnIm_nonpos
    ⟨(P _).high_mono (narrow L).1 (by linarith),low⟩)
  let f' s := turnIm (f s / π) ((P (z s)).Z Y)
  have der s (i : s ∈ Icc l r) : ∃ w ≤ 0, HasDerivAt f' w s := by
    have j := (sub i).1
    exact local_phase (h.germ _ j) (h.der _ j) (df _ j) (vel _ j)
      ((M ⟨s,j,rfl⟩).trans (le_add_of_le_of_nonneg (le_abs_self _) zero_le_one))
      kp.le dp.le de ⟨(P _).high_ge (narrow i).1,(narrow i).2⟩ nz
  refine Subjet.decreasing (f := f') lr
    (fun s i => (der s i).choose_spec.2.continuousAt.continuousWithinAt) ?_
  intro s i
  obtain ⟨w,n,b⟩ := der s i
  exact ⟨w, ⟨_,rfl,Eventually.of_forall (fun _ => le_rfl),b⟩, n⟩

public lemma phase (h : Flight P a b z z')
    (df : ∀ t ∈ Icc a b, HasDerivAt f (g t) t) (cg : ContinuousOn g (Icc a b))
    (vel : ∀ t ∈ Icc a b, ∀ v ∈ velocities P (z t), (z' t * v).im ≤ g t) :
    (P (z a)).UpperLoss (P (z b)) ((f b - f a)/π) := by
  intro p X x
  apply (P _).low_of_forall
  intro q lt
  let F ε t := f t - f a + ε * (t-a) + p*π
  obtain ⟨ε,e,le⟩ : ∃ ε > 0, F ε b / π ≤ q := by
    have c : ContinuousWithinAt (fun ε => F ε b / π) (Ioi 0) 0 := by unfold F; fun_prop
    have v : F 0 b / π < q := by
      simpa [F, add_div, mul_div_cancel_right₀ _ Real.pi_ne_zero, add_comm] using lt
    exact (eventually_mem_nhdsWithin.and (c.tendsto.eventually_le_const v)).exists
  refine (P _).low_mono (h.phase_move (f := F ε) (g := fun t => g t + ε)
    ?_ (cg.add continuousOn_const) e (by simpa using vel) ?_) le
  · intro t i
    simpa only [mul_one] using!
      ((((df t i).sub_const _).add (((hasDerivAt_id' t).sub_const a).const_mul ε)).add_const
        (p*π))
  · simpa [F, Real.pi_ne_zero]

end Flight
end OAI.NumberTheory.Langlands.Price
