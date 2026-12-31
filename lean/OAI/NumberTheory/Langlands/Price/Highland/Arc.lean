module

public import OAI.NumberTheory.Langlands.Price.Highland.Bands
import OAI.NumberTheory.Langlands.Price.PivotArc

/-!
# Phase transfer around the origin
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set
open CategoryTheory

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} {D d : ℕ} {A Y : ℝ}
variable {N : TriCat.{0}} {Q : Price N} {L : C.Obj ⥤ N.Obj}
variable {a δ r : ℝ}

def slope (D : ℕ) : ℝ := (belt D).α / (1+(belt D).α)
lemma slope_pos : 0 < slope D :=
  div_pos (belt D).grows.pos (add_pos zero_lt_one (belt D).grows.pos)
lemma slope_le : slope D ≤ 1 := by
  rw [slope, div_le_one (add_pos zero_lt_one (belt D).grows.pos)]
  linarith

def skid (D : ℕ) (A : ℝ) : ℝ := (belt D).B A + (D : ℝ)*32
lemma skid_pos : 0 < skid D A :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le ((belt D).grows.bound _)) (by positivity)

private lemma radius (ap : 0 < a) (yp : 0 < Y) :
    let r := a / (a/Y)^slope D
    (r/Y)^(belt D).α = (a/Y)^slope D := by
  dsimp
  have q := div_pos ap yp
  rw [div_right_comm,show a/Y/(a/Y)^slope D = (a/Y)^(1-slope D) by rw [Real.rpow_sub q,Real.rpow_one], ← Real.rpow_mul q.le]
  congr 1
  have := (belt D).grows.pos
  unfold slope; field_simp; ring

lemma skid_bridge (p : Drop P F D d Y A) (ap : 0 < a)
    {z w} (hz : z ∈ uhp) (hw : w ∈ uhp) (x : z.re ≤ a) (y : -a ≤ w.re) :
    (P z).UpperLoss (P w)
      (d + D*((z.im+w.im)/a) + skid D A * (a/Y)^slope D) := by
  have yp := p.y_pos
  set s := (a/Y)^slope D
  have sp : 0 < s := by unfold s; positivity
  let r := a / s
  have rp : 0 < r := by unfold r; positivity
  have av : a/r = s := by unfold r; field_simp
  have b : 0 ≤ (belt D).B A := zero_le_one.trans ((belt D).grows.bound _)
  by_cases k : 4*a ≤ r
  · have pivot : Pivot P r (d + (belt D).B A * s) := by
      rw [← show (r/Y)^(belt D).α = s from radius ap yp]
      exact (belt D).grows.pivot p rp
    refine (p.vertical.arc_bridge pivot (add_nonneg (by positivity) (mul_nonneg b sp.le))
      hz hw ap k x y).mono ?_
    rw [mul_div_assoc 32, av]
    unfold skid
    exact le_of_eq (by dsimp [s]; ring)
  · have l : (P z).UpperLoss (P w) D := (p.vertical.disp hz hw).low
    refine l.mono ?_
    have r4 := (div_lt_iff₀ sp).mp (lt_of_not_ge k)
    have ss : 1 ≤ 4*s := by
      apply le_of_mul_le_mul_left _ ap; linarith
    have h : (D : ℝ) ≤ skid D A * s := by
      unfold skid
      nlinarith
    refine h.trans (le_add_of_nonneg_left ?_)
    replace hz : 0 < z.im := hz
    replace hw : 0 < w.im := hw
    positivity

lemma angle_nonneg (d) (v) : 0 ≤ angle d v :=
  mul_nonneg (by positivity)
    (sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (Complex.arg_le_pi _)))

lemma angle_le (d) {v} (hv : v ∈ uhp) : angle d v ≤ d :=
  (mul_le_mul_of_nonneg_left
    (sub_le_self _ (div_nonneg (Complex.arg_nonneg_iff.mpr (le_of_lt hv)) Real.pi_pos.le))
    (by positivity)).trans_eq (mul_one _)

private lemma to_line (x : ℝ) :
    Tendsto (fun t : ℝ => (⟨x,t⟩ : ℂ)) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
  simp_rw [Complex.mk_eq_add_mul_I]
  simpa using tendsto_const_nhds.add
    (((Complex.continuous_ofReal.tendsto 0).mono_left
      (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)).mul_const I)

private lemma witness (D : ℕ) {ε : ℝ} (e : 0 < ε) {x : ℝ} (f : ℂ → ℝ)
    (h : Tendsto (fun t : ℝ => f ⟨x,t⟩) (𝓝[>] 0) (𝓝 0)) :
    ∃ v ∈ uhp, v.re = x ∧ f v + D*(4*v.im) ≤ ε := by
  have t := h.add (((show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) from
    tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (4 : ℝ)).const_mul (D : ℝ))
  rw [mul_zero,mul_zero,add_zero] at t
  obtain ⟨y,hy,h⟩ := ((eventually_mem_nhdsWithin).and (t.eventually (ge_mem_nhds e))).exists
  exact ⟨⟨x,y⟩,hy,rfl,h⟩

lemma right_edge (D d : ℕ) {ε} (e : 0 < ε) :
    ∃ v ∈ uhp, v.re = 1 ∧ (d - angle d v) + D*(4*v.im) ≤ ε := by
  apply witness D e
  have h : ((1 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl zero_lt_one
  have l := (Complex.continuousAt_arg h).tendsto.comp (to_line 1)
  simpa [angle,Function.comp_def] using tendsto_const_nhds (x := (d : ℝ)) |>.sub
    (((tendsto_const_nhds (x := (1:ℝ))).sub (l.div_const Real.pi)).const_mul (d : ℝ))

lemma left_edge (D d : ℕ) {x : ℝ} (n : x < 0) {ε} (e : 0 < ε) :
    ∃ v ∈ uhp, v.re = x ∧ angle d v + D*(4*v.im) ≤ ε := by
  apply witness D e
  have h : -(x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa)
  have l := (Complex.continuousAt_arg h).tendsto.comp (to_line x).neg
  have k : Complex.arg (-(x : ℂ)) = 0 := by
    rw [← Complex.ofReal_neg]; exact Complex.arg_ofReal_of_nonneg (by linarith)
  have t := (((tendsto_const_nhds (x := (1:ℝ))).sub
    ((l.add_const Real.pi).div_const Real.pi)).const_mul (d : ℝ))
  rw [k,zero_add,div_self Real.pi_ne_zero,sub_self,mul_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Function.comp_apply, angle,
    Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := ⟨x,y⟩) hy, sub_add_cancel]

end OAI.NumberTheory.Langlands.Price.Highland
