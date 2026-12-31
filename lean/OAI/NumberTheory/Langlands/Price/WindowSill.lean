module
public import OAI.NumberTheory.Langlands.Price.Vertical
public import OAI.NumberTheory.Langlands.Price.SchwarzTheorem
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# A trace estimate on interval [-3t,-t] under vertical control

P4. Compare at (-2t,t/8) using a quadratic harmonic barrier on the rectangle
[-3t,-t] × [δ,t] and vertical monotonicity on the sides and top; take δ → 0
by compactness (Dini trick).
-/

namespace OAI.NumberTheory.Langlands.Price
noncomputable section

open Set InnerProductSpace

private def bar (t : ℝ) (z : ℂ) : ℝ :=
  -1 + 2*(z.re/t+2)^2 + z.im/t * (5 - 2*(z.im/t))

variable {t : ℝ}

private lemma harmonic_bar (k m t : ℝ) (w : ℂ) :
    HarmonicAt (fun z => k * bar t z + m) w := by
  let f (z : ℂ) : ℂ := -1 + 2*(z*t⁻¹+2)^2 - (5*Complex.I)*(z*t⁻¹)
  have h : AnalyticAt ℂ (fun z => k * f z + m) w := by dsimp [f]; fun_prop
  have he : (fun z => k * bar t z + m) = (Complex.re ∘ fun z => k * f z + m) := by
    ext z
    simp [bar, f, pow_two, div_eq_mul_inv, -Complex.ofReal_inv]
    left
    ring
  rw [he]
  exact h.harmonicAt_re

private def watch (t : ℝ) : ℂ := ⟨-2*t,t/8⟩

private lemma bar_watch (ht : 0 < t) : bar t (watch t) < 0 := by
  unfold bar watch
  dsimp
  rw [mul_div_cancel_right₀ _ ht.ne', div_right_comm t 8 t, div_self ht.ne']
  norm_num

private def box (t d : ℝ) := Complex.reProdIm (Icc (-3*t) (-t)) (Icc d t)

private lemma frontier_bar {d : ℝ} {z : ℂ} (ht : 0 < t) (hd : 0 < d)
    (hd' : d ≤ t) (h : z ∈ frontier (box t d)) :
    (z.im = d ∧ -1 ≤ bar t z) ∨ 1 ≤ bar t z := by
  have aux {s : ℝ} (h : s ∈ Icc d t) : 0 ≤ s/t * (5 - 2*(s/t)) := by
    have := (div_le_one ht).mpr h.2
    have := hd.trans_le h.1
    exact mul_nonneg (by positivity) (by linarith)
  have p := sq_nonneg (z.re/t+2)
  rw [box, Complex.frontier_reProdIm, frontier_Icc hd', frontier_Icc (by linarith),
    closure_Icc, closure_Icc] at h
  unfold bar
  rcases h with ⟨-, hy|hy⟩|⟨hx|hx,hy⟩
  · left
    exact ⟨hy, by rw [hy]; linarith [aux (left_mem_Icc.mpr hd')]⟩
  · right
    rw [mem_singleton_iff] at hy
    rw [hy, div_self ht.ne']
    linarith
  · right
    rw [hx, mul_div_cancel_right₀ _ ht.ne']
    linarith [aux hy]
  · right
    rw [mem_singleton_iff] at hx
    rw [hx, neg_div, div_self ht.ne']
    linarith [aux hy]

variable {f : ℂ → ℝ}

private lemma dini_line
    (mon : ∀ x, MonotoneOn (fun y => f ⟨x,y⟩) (Ioi 0))
    (con : ContinuousOn f uhp) {a b M : ℝ} (ht : 0 < t)
    (bound : ∀ x ∈ Icc a b, ∃ y, 0 < y ∧ f ⟨x,y⟩ < M) :
    ∃ d ∈ Ioc 0 t, ∀ x ∈ Icc a b, f ⟨x,d⟩ < M := by
  let U := fun y : Ioi (0:ℝ) => {x | f ⟨x,y⟩ < M}
  have op (y) : IsOpen (U y) := isOpen_lt (con.comp_continuous
    (by simp only [Complex.mk_eq_add_mul_I]; fun_prop) (fun _ => y.prop)) continuous_const
  have dir {y z} (h : y ≤ z) : U z ⊆ U y :=
    fun x hx => lt_of_le_of_lt (mon x y.2 z.2 h) hx
  obtain ⟨y,hy⟩ := (@isCompact_Icc ℝ _ _ _ a b).elim_directed_cover U op
    (fun x hx => by
      obtain ⟨y,y0,yx⟩ := bound x hx
      exact mem_iUnion.mpr ⟨⟨y,y0⟩,yx⟩)
    (fun y z => ⟨min y z, dir (min_le_left ..), dir (min_le_right ..)⟩)
  have h := lt_min y.2 ht
  refine ⟨_, ⟨h, min_le_right ..⟩, fun x hx =>
    lt_of_le_of_lt (mon x h y.2 (min_le_left ..)) (hy hx)⟩

private lemma sill {k : ℝ}
    (h : LogSubharmonic f uhp)
    (mon : ∀ x, MonotoneOn (fun y => f ⟨x,y⟩) (Ioi 0))
    (ht : 0 < t) (hk : 0 < k)
    (bd : ∀ x ∈ Icc (-3*t) (-t), f ⟨x,t⟩ ≤ Real.exp k * f (watch t)) :
    ∃ x ∈ Icc (-3*t) (-t), ∀ y : ℝ, 0 < y → Real.exp (-k) * f (watch t) ≤ f ⟨x,y⟩ := by
  rcases le_or_gt (f (watch t)) 0 with n|p
  · exact ⟨_, right_mem_Icc.mpr (by linarith), fun y hy =>
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le n).trans (h.nonneg _ hy)⟩
  by_contra! bound
  obtain ⟨d,⟨hd,dw⟩,bottom⟩ := dini_line mon h.continuousOn (by positivity : 0 < t/8) bound
  let m := Real.log (f (watch t))
  let g (z) := k * bar t z + m
  have eg (z) : Real.exp (g z) = Real.exp (k * bar t z) * f (watch t) := by
    unfold g m
    rw [Real.exp_add, Real.exp_log p]
  have fail : Real.exp (g (watch t)) < f (watch t) := by
    rw [eg, mul_lt_iff_lt_one_left p, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg hk (bar_watch ht)
  have cpt : IsCompact (box t d) := isCompact_Icc.reProdIm isCompact_Icc
  have inw : watch t ∈ box t d :=
    ⟨⟨by simp [watch]; linarith, by simp [watch]; linarith⟩, dw, by simp [watch]; linarith⟩
  refine fail.not_ge (h.compare _ cpt (fun _ hz => hd.trans_le hz.2.1) g
    (by unfold g bar; fun_prop) (fun _ _ => harmonic_bar ..) ?_ _ inw)
  intro z hz
  have zin := cpt.isClosed.frontier_subset hz
  rw [eg]
  rcases frontier_bar ht hd (by linarith) hz with ⟨bot,b⟩|b
  · have sm : f z ≤ Real.exp (-k) * f (watch t) := by
      simpa [← bot] using (bottom z.re zin.1).le
    refine sm.trans ?_
    gcongr
    linarith [mul_le_mul_of_nonneg_left b hk.le]
  · refine (mon z.re (hd.trans_le zin.2.1) ht zin.2.2).trans ((bd z.re zin.1).trans ?_)
    gcongr
    linarith [mul_le_mul_of_nonneg_left b hk.le]

/-- Some vertical line above the neighboring interval retains the mass
at (0,t) up to a uniform factor. -/
public lemma Vertical.sill_mass {C : TriCat.{0}} {P : ℂ → Price C} {J : ℝ}
    (h : Vertical P J) (p : HoloOn P uhp) (X : C) (ht : 0 < t) :
    ∃ a ∈ Icc t (3*t), ∀ y : ℝ, 0 < y →
      (P ⟨0,t⟩).mass X ≤ Real.exp (64*J+2) * (P ⟨-a,y⟩).mass X := by
  have nj := h.nonneg
  let k := 32*J+1
  have bd (x : ℝ) (lo : -3*t ≤ x) (hi : x ≤ 0) :
      (P ⟨x,t⟩).mass X ≤ Real.exp k * (P (watch t)).mass X := by
    refine ((h.close (by change 0 < t/8; positivity) ht).mono ?_).mass _
    have n : ‖(⟨x,t⟩ : ℂ) - watch t‖ ≤ 4*t := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [watch, Complex.sub_re, Complex.sub_im]
      rw [abs_of_pos (by linarith : 0 < t - t/8), ← le_sub_iff_add_le, abs_le]
      constructor <;> linarith
    rw [min_eq_left (by change t/8 ≤ t; linarith)]
    calc
      _ ≤ J/(t/8) * (4*t) := mul_le_mul_of_nonneg_left n (by change 0 ≤ J/(t/8); positivity)
      _ = 32*J := by field_simp; ring
      _ ≤ k := by unfold k; linarith
  obtain ⟨x,⟨lo,hi⟩,big⟩ := sill ((schwarz_theorem p).1 X)
    (fun x y hy z _ l => h.mass (z := ⟨x,y⟩) (w := ⟨x,z⟩) hy l rfl X) ht (by unfold k; positivity : 0 < k)
    (fun x hx => bd x hx.1 (hx.2.trans (by linarith)))
  refine ⟨-x, ⟨by linarith, by linarith⟩, fun y hy => ?_⟩
  have m := big y hy
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at m
  rw [neg_neg, show 64*J+2 = k + k by unfold k; ring, Real.exp_add, mul_assoc]
  exact (bd 0 (by linarith) le_rfl).trans (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le)

end
end OAI.NumberTheory.Langlands.Price
