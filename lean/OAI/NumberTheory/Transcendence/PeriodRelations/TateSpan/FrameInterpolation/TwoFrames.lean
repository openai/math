module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Degree
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation

open Filter Topology Metric MixedTate Interpolation
open scoped ComplexConjugate

open PowerSeries in
lemma normalized : betas *
    (PowerSeries.rescale (2:ℝ) (PowerSeries.exp ℝ) - 1) = 2 * PowerSeries.X := by
  have := congrArg (rescale (2:ℝ)) (bernoulliPowerSeries_mul_exp_sub_one ℝ)
  simpa [betas,map_ofNat] using this

open PowerSeries in
lemma beta_zero : beta 0 = 1 := by
  simp [beta, betas, bernoulliPowerSeries]

variable {z : ℂ}

private lemma norm_index (k n : ℕ) : 1 ≤ ‖((k:ℂ)+1)^n‖ := by
  rw [norm_pow, ← Nat.cast_add_one, Complex.norm_natCast]
  exact one_le_pow₀ (by simp)

lemma converges (n : ℕ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => z^(k+1) / ((k:ℂ)+1)^n) (li n z) := by
  refine Summable.hasSum (.of_norm_bounded (summable_geometric_of_lt_one
    (norm_nonneg _) hz) (fun k => ?_))
  rw [norm_div, norm_pow]
  exact (div_le_self (by positivity) (norm_index k n)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega))

lemma li_one (hz : ‖z‖ < 1) : li 1 z = -Complex.log (1-z) := by
  have := Complex.hasSum_taylorSeries_neg_log hz
  rw [← hasSum_nat_add_iff' 1] at this
  simpa [li] using this.tsum_eq

lemma li_conj (n : ℕ) : li n (conj z) = conj (li n z) := by
  simp [li, Complex.conj_tsum]

lemma li_deriv (n : ℕ) (hz : ‖z‖ < 1) (ne : z ≠ 0) :
    HasDerivAt (li (n+1)) (li n z / z) z := by
  unfold li
  rw [← tsum_div_const, tsum_congr (g := fun k : ℕ => z^k / ((k:ℂ)+1)^n) (by
    intro k; rw [pow_succ]; field_simp)]
  obtain ⟨r, hz, hr⟩ := exists_between hz
  have rp := (norm_nonneg _).trans_lt hz
  exact hasDerivAt_tsum_of_isPreconnected
    (g' := fun (k : ℕ) (w : ℂ) => w^k / ((k:ℂ)+1)^n)
    (summable_geometric_of_lt_one rp.le hr)
    isOpen_ball (convex_ball _ _).isPreconnected
    (fun k w _ => by
      convert! ((hasDerivAt_id' w).pow (k+1)).div_const _ using 1
      have : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
      rw [pow_succ]; field_simp)
    (fun k w hw => by
      rw [norm_div, norm_pow]
      exact (div_le_self (by positivity) (norm_index k n)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le _))
    (mem_ball_self rp) (by simp) (mem_ball_zero_iff.mpr hz)

def mid : ℂ := 2⁻¹

def D := ball (1:ℂ) 1

lemma slit (hz : z ∈ D) : z ∈ Complex.slitPlane := by
  have e := (Complex.abs_re_le_norm (z-1)).trans_lt
    (by rw [← dist_eq_norm]; exact hz : ‖z-1‖ < 1)
  left
  simp [abs_lt] at e
  linarith

lemma nx (hz : z ∈ D) : z ≠ 0 := Complex.slitPlane_ne_zero (slit hz)

lemma midD : mid ∈ D := by norm_num [mid,D,mem_ball, dist_eq_norm]

lemma midMem : mid ∈ ball 0 1 := by norm_num [mid,mem_ball]

lemma mid_ne : mid ≠ 0 := nx midD

lemma mid_flip : 1 - mid = mid := by norm_num [mid]

lemma mid_conj : conj mid = mid := by simp [mid,map_ofNat]

def moment (j : ℕ) (z : ℂ) := z^j / j.factorial

lemma moment_deriv (j : ℕ) (z : ℂ) :
    HasDerivAt (moment (j+1)) (moment j z) z := by
  unfold moment
  convert! ((hasDerivAt_id' z).pow (j+1)).div_const _ using 1
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
  field_simp

/-- Peel one logarithm; the remainder extends to the right disk. -/
lemma extend (j : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧
      ∀ z ∈ D ∩ ball 0 1, g z = li (j+1) z +
        Complex.log (1-z) * moment j (Complex.log z) := by
  induction j with
  | zero =>
    exact ⟨_, differentiableOn_const 0, fun z hz => by
      rw [li_one (mem_ball_zero_iff.mp hz.2)]
      simp [moment]⟩
  | succ j ih =>
    obtain ⟨g, dg, hg⟩ := ih
    let m := moment (j+1) ∘ Complex.log
    let f z := li (j+1+1) z + Complex.log (1-z) * m z
    let h z := g z / z + dslope m 1 z
    have dm {z} (hz : z ∈ D) := (moment_deriv j _).comp z (Complex.hasDerivAt_log (slit hz))
    have dh : DifferentiableOn ℂ h D :=
      (dg.div differentiableOn_id (fun _ hz => nx hz)).add
        ((Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).2
          (fun _ hz => (dm hz).differentiableAt.differentiableWithinAt))
    obtain ⟨a, am, da⟩ := dh.isExactOn_ball.with_val_at mid (f mid)
    refine ⟨a, (fun _ hz => (da _ hz).differentiableAt.differentiableWithinAt), fun z hz => ?_⟩
    have step (w : ℂ) (hw : w ∈ D ∩ ball 0 1) : HasDerivAt (a-f) 0 w := by
      rw [← sub_self (h w)]
      refine (da w hw.1).sub ?_
      have e := mem_ball_zero_iff.mp hw.2
      have q : 1-w ∈ D := by simpa [D,mem_ball,dist_eq_norm]
      convert! (li_deriv (j+1) e (nx hw.1)).add
        ((((hasDerivAt_id' w).const_sub 1).clog (slit q)).mul (dm hw.1)) using 1
      have mw : w ≠ 1 := by rintro rfl; simp at e
      unfold h
      rw [hg _ hw, dslope_of_ne _ mw, slope,
        show m 1 = 0 by simp [m,moment]]
      rw [smul_eq_mul, vsub_eq_sub, ← neg_sub 1 w, inv_neg]
      simp only [m,Function.comp_apply]
      ring
    have := (isOpen_ball.inter isOpen_ball).is_const_of_deriv_eq_zero
      ((convex_ball ..).inter (convex_ball ..)).isPreconnected
      (fun _ hw => (step _ hw).differentiableAt.differentiableWithinAt)
      (fun _ hw => (step _ hw).deriv) hz ⟨midD,midMem⟩
    change a z = f z
    simpa [am, sub_eq_zero] using this

def lens := D ∩ ball 0 1

lemma lens_mid : mid ∈ lens := ⟨midD, midMem⟩

lemma lens_nhds : lens ∈ 𝓝 mid :=
  (isOpen_ball.inter isOpen_ball).mem_nhds lens_mid

def flip (z : ℂ) := 1-z

lemma flip_lens (hz : z ∈ lens) : flip z ∈ lens := by
  constructor
  · simpa [flip,D,mem_ball,dist_eq_norm] using hz.2
  · simpa [flip, D, mem_ball, ← dist_eq_norm, dist_comm 1 z] using hz.1

/-- A log variable separates by the exponential half-plane. -/
lemma unlock (f : ℂ → ℂ → ℂ)
    (deg : ∀ x, ∃ d, DegreeLE d (f x))
    (diff : ∀ t : ℂ, ‖Complex.exp t‖ < 1 →
      DifferentiableAt ℂ (fun u => f (Complex.exp u) u) t)
    (h : ∀ᶠ x in 𝓝 mid, f x (Complex.log x) = 0)
    (x) (hx : x ∈ lens) (y : ℂ) :
    f x y = 0 := by
  let g u := f (Complex.exp u) u
  let S := {u : ℂ | u.re < 0}
  have op : IsOpen S := isOpen_lt Complex.continuous_re continuous_const
  have mem (u) : u ∈ S ↔ ‖Complex.exp u‖ < 1 := by simp [S,Complex.norm_exp]
  have base : Complex.log mid ∈ S := by
    simpa [mem, Complex.exp_log mid_ne] using mem_ball_zero_iff.mp midMem
  have ds : DifferentiableOn ℂ g S := fun u hu =>
    (diff u ((mem u).mp hu)).differentiableWithinAt
  have ev : g =ᶠ[𝓝 (Complex.log mid)] 0 := by
    have exp := Complex.continuous_exp.tendsto (Complex.log mid)
    rw [Complex.exp_log mid_ne] at exp
    have im : (Complex.log mid).im = 0 := by
      rw [show mid = ((2⁻¹:ℝ):ℂ) by simp [mid], ← Complex.ofReal_log (by norm_num)]
      exact Complex.ofReal_im _
    filter_upwards [exp.eventually h,
      (Complex.continuous_im.tendsto _)
        (Ioo_mem_nhds (im.symm ▸ neg_lt_zero.mpr Real.pi_pos)
          (im.symm ▸ Real.pi_pos))] with u eu hu
    rw [Complex.log_exp hu.1 hu.2.le] at eu
    exact eu
  have zero := (ds.analyticOnNhd op).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_lt 0).isPreconnected base ev
  let τ := 2 * Real.pi * Complex.I
  have ne : τ ≠ 0 := by simp [τ,Real.pi_ne_zero]
  let a := Complex.log x
  obtain ⟨d,hd⟩ := deg x
  rw [show y = a + ((y - a)/τ) • τ by rw [smul_eq_mul,div_mul_cancel₀ _ ne]; ring]
  refine hd.line_zero_pos_nat _ _ (fun n => ?_) _
  let u := a + ((n+1:ℕ):ℂ) • τ
  have eu : Complex.exp u = x := by
    rw [show u = Complex.log x + ((n+1:ℕ):ℂ) * τ from rfl,
      Complex.exp_add, Complex.exp_log (nx hx.1),
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [show f x u = g u by simp [g,eu]]
  exact zero (by simpa [mem,eu] using mem_ball_zero_iff.mp hx.2)

section

variable {ι κ : Type}

/-- Toy polynomial syntax. -/
inductive PP : ((ι → ℂ) → ℂ) → Prop
  | c (b : ℂ) : PP (fun _ => b)
  | X (i : ι) : PP (fun u => u i)
  | add {p q} : PP p → PP q → PP (fun u => p u + q u)
  | mul {p q} : PP p → PP q → PP (fun u => p u * q u)

namespace PP

variable {p q : (ι → ℂ) → ℂ}

lemma sub (hp : PP p) (hq : PP q) : PP (fun u => p u - q u) := by
  simpa [sub_eq_add_neg] using hp.add ((c (-1)).mul hq)

lemma div (hp : PP p) (z : ℂ) : PP (fun u => p u / z) := by
  simp only [div_eq_mul_inv]; exact hp.mul (.c _)

lemma pow (hp : PP p) (n : ℕ) : PP (fun u => (p u)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .c _
  | succ n ih => simp only [pow_succ]; exact ih.mul hp

lemma sum (s : Finset κ) {f : κ → (ι → ℂ) → ℂ} (h : ∀ i ∈ s, PP (f i)) :
    PP (fun u => ∑ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .c _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h _ (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma aeval (P : MvPolynomial ι ℂ) : PP (fun u => MvPolynomial.aeval u P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp; exact .c _
  | add _ _ a b => simp only [map_add]; exact a.add b
  | mul_X _ _ a =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact a.mul (.X _)

lemma comp (hp : PP p) {g : (κ → ℂ) → ι → ℂ}
    (hg : ∀ i, PP (fun u => g u i)) :
    PP (fun u => p (g u)) := by
  induction hp with
  | c => exact .c _
  | X => exact hg _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

lemma deg (hp : PP p) {E : Type} [AddCommGroup E] [Module ℂ E] {g : E → ι → ℂ}
    (hg : ∀ i, ∃ d, DegreeLE d (fun u => g u i)) :
    ∃ d, DegreeLE d (fun u => p (g u)) := by
  induction hp with
  | c => exact ⟨0,.const _⟩
  | X => exact hg _
  | add _ _ a b =>
    obtain ⟨d,a⟩ := a
    obtain ⟨e,b⟩ := b
    exact ⟨max d e,(a.mono (le_max_left ..)).add (b.mono (le_max_right ..))⟩
  | mul _ _ a b =>
    obtain ⟨d,a⟩ := a
    obtain ⟨e,b⟩ := b
    exact ⟨d+e,a.mul b⟩

lemma diff (hp : PP p) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ι → ℂ} {x : E}
    (hg : ∀ i, DifferentiableAt ℂ (fun u => g u i) x) :
    DifferentiableAt ℂ (fun u => p (g u)) x := by
  induction hp with
  | c => exact differentiableAt_const _
  | X => exact hg _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

end PP
end

variable {L : ℕ}

/-- Vector of polylogarithms. -/
def hues (L : ℕ) (x : ℂ) (i : Fin L) : ℂ := li (i.val + 1) x

def moments (L : ℕ) (x : ℂ) (i : Fin L) := moment i.val x

lemma hues_diff {x} (lt : ‖x‖ < 1) (ne : x ≠ 0) (i : Fin L) :
    DifferentiableAt ℂ (fun z => hues L z i) x :=
  (li_deriv _ lt ne).differentiableAt

lemma right_move {p : (Fin L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ x ∈ lens, p (hues L x) = 0)
    (x) (hx : x ∈ lens) (s : ℂ) :
    p (hues L x + s • moments L (Complex.log x)) = 0 := by
  choose g dg hg using fun i : Fin L => extend i.val
  let view z u i := g i z - u * moments L (Complex.log z) i
  have eq z (hz : z ∈ lens) :
      view z (Complex.log (1-z)) = hues L z := by
    funext i
    simp [view,hg _ z hz,moments,hues]
  let t := Complex.log (1-x) - s
  have e : hues L x + s • moments L (Complex.log x) = view (1 - flip x) t := by
    rw [← eq x hx,flip, sub_sub_cancel]
    funext i
    simp only [view, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine unlock (fun z u => p (view (1-z) u)) (fun z => ?_) (fun b hb => ?_) ?_
    (flip x) (flip_lens hx) t
  · refine hp.deg (fun i => ?_)
    exact ⟨1, DegreeLE.sub (.const _) (.mul (d:=1) (e:=0) .id (.const _))⟩
  · refine hp.diff (fun i => ?_)
    have mem : 1 - Complex.exp b ∈ D := by simp [D,mem_ball,hb]
    have dz : DifferentiableAt ℂ (fun u => 1 - Complex.exp u) b :=
      (Complex.differentiableAt_exp (x:=b)).const_sub 1
    exact (((dg i).differentiableAt (isOpen_ball.mem_nhds mem)).comp b
      (f := fun u => 1 - Complex.exp u) dz).sub
      (differentiableAt_id.mul (((dz.clog (slit mem)).pow _).div_const _))
  · filter_upwards [lens_nhds] with z hz
    have em := eq (1-z) (flip_lens hz)
    rw [sub_sub_cancel] at em
    rw [em]
    exact h _ (flip_lens hz)

lemma move {p : (Fin L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ x ∈ lens, p (hues L x) = 0)
    (x) (hx : x ∈ lens) (s t : ℂ) :
    p (hues L x + s • moments L t) = 0 := by
  refine unlock (fun z u => p (hues L z + s • moments L u))
    (fun z => ?_) (fun b hb => ?_) ?_ x hx t
  · refine hp.deg (fun i => ?_)
    change ∃ d, DegreeLE d (fun u => hues L z i + s * (u ^ i.val / _))
    simp only [div_eq_mul_inv]
    exact ⟨_, DegreeLE.add (.const _) (.mul (d:=0) (.const _) (.mul (e:=0)
      (.pow .id _) (.const _)))⟩
  · exact hp.diff (fun i => ((hues_diff hb (Complex.exp_ne_zero b) i).comp _
      Complex.differentiableAt_exp).add ((differentiableAt_const _).mul
        ((differentiableAt_id.pow _).div_const _)))
  · filter_upwards [lens_nhds] with z hz
    exact right_move hp h z hz s

lemma ff {p : (Fin L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ x ∈ lens, p (hues L x) = 0) (b) : p b = 0 := by
  let t (i : Fin L) := (i.val : ℂ)
  have surj : Function.Surjective (Matrix.vandermonde t).transpose.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro i j e
    ext
    simpa [t] using e
  let vec := b - hues L mid
  obtain ⟨a,ea⟩ := surj (fun i => vec i * i.val.factorial)
  let shift (s : Finset (Fin L)) := ∑ j ∈ s, a j • moments L (t j)
  have step (s : Finset (Fin L)) :
      ∀ x ∈ lens, p (hues L x + shift s) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa [shift]
    | @insert j s hj ih =>
      intro x hx
      unfold shift
      rw [Finset.sum_insert hj, ← add_assoc]
      exact move (p := fun y => p (y + shift s))
        (hp.comp (fun _ => PP.add (.X _) (.c _))) ih x hx (a j) (t j)
  have e : shift .univ = vec := by
    funext i
    rw [← mul_div_cancel_right₀ (vec i)
      (show (i.val.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero _), ← congrFun ea i]
    simp [shift, Matrix.mulVec, dotProduct, Finset.sum_div,
      Matrix.vandermonde_apply, moments, moment, mul_div_assoc', mul_comm]
  simpa [e,vec] using step .univ mid lens_mid

/-- Plain-branch data. -/
abbrev Box (L : ℕ) := Option (Fin L)

def pack (u : ℂ) (v : Fin L → ℂ) : Box L → ℂ
  | none => u
  | some i => v i

def panel (L : ℕ) (x : ℂ) := pack (Complex.log x) (hues L x)

lemma panel_diff {x} (hx : x ∈ lens) (i : Box L) :
    DifferentiableAt ℂ (fun z => panel L z i) x := by
  cases i
  · exact (Complex.hasDerivAt_log (slit hx.1)).differentiableAt
  · exact hues_diff (mem_ball_zero_iff.mp hx.2) (nx hx.1) _

/-- Algebraic independence on a germ. -/
lemma panel_free {p : (Box L → ℂ) → ℂ} (hp : PP p)
    (h : ∀ᶠ x in 𝓝 mid, p (panel L x) = 0)
    (b) : p b = 0 := by
  rw [show b = pack (b none) (fun i => b (some i)) by funext i; cases i <;> rfl]
  refine ff (p := fun w => p (pack _ w))
    (hp.comp ?_) (fun x hx => ?_) _
  · rintro (_|_)
    · exact .c _
    · exact .X _
  · refine unlock (fun z u => p (pack u (hues L z))) (fun z => ?_) (fun t ht => ?_) h x hx _
    · refine hp.deg ?_
      rintro (_|_)
      · exact ⟨1,.id⟩
      · exact ⟨0,.const _⟩
    · refine hp.diff ?_
      rintro (_|_)
      · exact differentiableAt_id
      · exact (hues_diff ht (Complex.exp_ne_zero t) _).comp _ Complex.differentiableAt_exp

end OAI.NumberTheory.Transcendence.PeriodRelations.TateSpan.FrameInterpolation
