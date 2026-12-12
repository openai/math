module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.SecondMoment
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Dilation
import Mathlib.Analysis.Complex.Schwarz

/-!
# Analytic steps along a horizontal disk

Mean-value identities control the change of frame, its discrepancy from the given frame on the
graded subquotient, and the remaining energy up to the boundary.
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open scoped Kronecker
open MeasureTheory

local notation "Mat" I:max => Matrix I I ℂ
local notation "D" => closedBall (0 : ℂ) 1
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

/-- Costed circle step. -/
@[expose]
def Bill (f : Circle → ℝ) (a : ℝ) : Prop :=
  Integrable f circleMeasure ∧ (∫ z, f z ∂circleMeasure) ≤ a

theorem Bill.const (a : ℝ) : Bill (fun _ => a) a := ⟨integrable_const _, by simp⟩

variable {f g : Circle → ℝ} {a b : ℝ}

theorem Bill.add (h : Bill f a) (h' : Bill g b) :
    Bill (fun z => f z + g z) (a+b) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1]; exact add_le_add h.2 h'.2⟩

theorem Bill.mul (h : Bill f a) (hb : 0 ≤ b) :
    Bill (fun z => b * f z) (b * a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.2 hb⟩

theorem Bill.weaken (h : Bill f a) (hab : a ≤ b) : Bill f b := ⟨h.1,h.2.trans hab⟩

private theorem risky {F : ℂ → Mat α} {B : ℝ}
    (h : DifferentiableOn ℂ F D) (hb : ∀ z : Circle, ‖F z - F 0‖ ≤ B) :
    Bill (fun z => ‖F z‖^2) (‖F 0‖^2 + B^2) := by
  have hc : Continuous (fun z : Circle => F z) :=
    h.continuousOn.comp_continuous (by fun_prop) (fun z => by simp)
  exact ⟨CAT.loop_integrable (hc.norm.pow 2), matrix_risk h hb⟩

theorem halfUnit {X : Mat α} (h : ‖X - 1‖ ≤ 1/2) : IsUnit X := by
  have h' : ‖1 - X‖ < 1 := by rw [norm_sub_rev]; exact h.trans_lt (by norm_num)
  rw [← sub_sub_cancel 1 X]
  exact (Units.oneSub _ h').isUnit

@[expose] def up (X R : Mat α) (w : ℂ) : Mat α :=
  X * NormedSpace.exp (w • R)

@[simp] theorem up_zero (X R : Mat α) : up X R 0 = X := by simp [up]

private theorem up_diff (X R : Mat α) : Differentiable ℂ (up X R) := by
  unfold up
  fun_prop

private theorem up_der (X R : Mat α) : HasDerivAt (up X R) (X * R) 0 := by
  simpa using! (hasDerivAt_exp_smul_const R (0 : ℂ)).const_mul X

private theorem excursion (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ U : Mat (α × Fin d), ‖U - 1‖ ≤ 1/4 →
      ∀ S : Mat α, ‖S - 1‖ ≤ 1 →
      ∀ w : ℂ, ‖w‖ < 1 →
        ‖up U (S ⊗ₖ stem d) w - U‖ ≤ C * ‖w‖ := by
  have k : Continuous (fun S : Mat α => S ⊗ₖ stem d) := by
    apply continuous_matrix
    rintro ⟨i,j⟩ ⟨l,r⟩
    exact (continuous_id.matrix_elem i l).mul continuous_const
  let F (p : (Mat (α × Fin d)) × (Mat α) × ℂ) :=
    up p.1 (p.2.1 ⊗ₖ stem d) p.2.2 - p.1
  have cf : Continuous F := by
    have kr := k.comp (continuous_fst.comp continuous_snd :
      Continuous (fun p : (Mat (α × Fin d)) × (Mat α) × ℂ => p.2.1))
    exact (continuous_fst.mul
      (NormedSpace.exp_continuous.comp ((continuous_snd.comp continuous_snd).smul kr))).sub
      continuous_fst
  obtain ⟨B,hB⟩ := ((isCompact_closedBall 1 (1/4)).prod
    ((isCompact_closedBall 1 1).prod (isCompact_closedBall 0 1)))
    |>.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max 1 B, by positivity, fun U hU S hS w hw => ?_⟩
  let f := up U (S ⊗ₖ stem d)
  have maps : Set.MapsTo f (ball 0 1) (closedBall (f 0) (max 1 B)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, show f 0 = U by simp [f]]
    exact le_max_of_le_right (hB (U,S,w) ⟨by simpa [dist_eq_norm] using hU,
      by simpa [dist_eq_norm] using hS, ball_subset_closedBall hw⟩)
  simpa [dist_eq_norm, f] using!
    Complex.dist_le_div_mul_dist_of_mapsTo_ball (up_diff _ _).differentiableOn
      maps (show w ∈ ball 0 1 by simpa)

structure Route (p : α → Fin d) (ε : ℝ) (g : ℂ → Mat α) : Prop where
  pos : 0 < ε
  lim : ε ≤ 1/2
  near (z : ℂ) (hz : z ∈ D) : ‖g z - 1‖ ≤ ε
  horiz : Horizontal (fun i => ((p i).val : ℤ)) g

section

variable {p : α → Fin d} {ε : ℝ} {g : ℂ → Mat α}

open scoped Matrix.Norms.Operator in
private theorem Route.der_aux (h : Route p ε g) {z : ℂ} (hz : z ∈ D) :
    DifferentiableAt ℂ g z :=
  (h.horiz.hol z hz).differentiableAt

private theorem Route.der (h : Route p ε g) {z : ℂ} (hz : z ∈ D) :
    HasDerivAt g (deriv g z) z :=
  (h.der_aux hz).hasDerivAt

private theorem Route.diff (h : Route p ε g) : DifferentiableOn ℂ g D :=
  fun _ hz => (h.der hz).differentiableAt.differentiableWithinAt

end

private theorem tangent (p : α → Fin d) :
    ∃ c : ℝ, 0 < c ∧ ∀ {ε : ℝ} {g : ℂ → Mat α}, Route p ε g → ∀ z ∈ D,
      ∃ (t : ℂ) (S A : Mat α),
        ‖t‖ ≤ ε⁻¹ ∧
        (‖t‖ * ‖deriv g z‖)^2 + ε^2 * ‖t‖^2 = c ∧
        g z * A = t • deriv g z ∧
        Phase S ∧ ‖S - 1‖ ≤ 1 ∧ ‖A‖ ≤ 1 ∧ Linked p (S ⊗ₖ stem d) A := by
  obtain ⟨r,hr,dilate⟩ := dilation p
  let k := min r 1 / 2
  have hk : 0 < k := by unfold k; positivity
  have hk' : k ≤ 1 := by unfold k; linarith [min_le_right r 1]
  refine ⟨k^2, by positivity, ?_⟩
  intro ε g h z hz
  have he := h.pos
  let v := deriv g z
  let m := Real.sqrt (‖v‖^2 + ε^2)
  have hm : 0 < m := by unfold m; positivity
  have hm2 : m^2 = ‖v‖^2 + ε^2 := Real.sq_sqrt (by positivity)
  have hmε : ε ≤ m := le_of_sq_le_sq (by rw [hm2]; linarith [sq_nonneg ‖v‖]) hm.le
  let t : ℂ := (k/m : ℝ)
  have ht : ‖t‖ = k/m := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let G := g z
  have hG : ‖G - 1‖ ≤ 1/2 := (h.near z hz).trans h.lim
  let A := t • (G⁻¹ * v)
  have tan : G * A = t • v := by
    unfold A
    rw [Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (halfUnit hG)), one_mul]
  have small : ‖A‖ ≤ min r 1 := by
    have gA : ‖G * A‖ ≤ k := by
      rw [tan,norm_smul,ht]
      have hv : ‖v‖ ≤ m := le_of_sq_le_sq (by rw [hm2]; linarith [sq_nonneg ε]) hm.le
      calc
        _ ≤ k/m * m := by gcongr
        _ = k := div_mul_cancel₀ _ hm.ne'
    have gap : ‖G * A - A‖ ≤ (1/2) * ‖A‖ := by
      simpa [sub_mul] using (norm_mul_le (G - 1) A).trans
        (mul_le_mul_of_nonneg_right hG (norm_nonneg _))
    rw [norm_sub_rev] at gap
    unfold k at gA
    linarith [norm_sub_norm_le A (G*A)]
  obtain ⟨S,hS,phase,l⟩ := dilate A ((h.horiz.step z hz).smul t) (le_min_iff.mp small).1
  refine ⟨t,S,A,?_,?_,tan,phase,hS,(le_min_iff.mp small).2,l⟩
  · rw [ht, ← one_div]
    gcongr
  · change (_ * ‖v‖)^2 + _ = _
    calc
      _ = ‖t‖^2 * m^2 := by rw [hm2]; ring
      _ = _ := by rw [← mul_pow, ht, div_mul_cancel₀ _ hm.ne']

@[expose] def reserve (ε : ℝ) (g : ℂ → Mat α) (z : ℂ) : ℝ :=
  (ε^2 - ‖g z - 1‖^2) + ε^2 * (1 - ‖z‖^2)

section

variable {p : α → Fin d} {ε : ℝ} {g : ℂ → Mat α}

theorem Route.reserve_nonneg (h : Route p ε g) {z : ℂ} (hz : z ∈ D) :
    0 ≤ reserve ε g z := by
  refine add_nonneg (sub_nonneg.mpr (by gcongr; exact h.near z hz))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_))
  exact pow_le_one₀ (norm_nonneg z) (by simpa using hz)

theorem reserve_le (z : ℂ) : reserve ε g z ≤ 2 * ε^2 := by
  unfold reserve
  linarith [sq_nonneg ‖g z - 1‖, mul_nonneg (sq_nonneg ε) (sq_nonneg ‖z‖)]

private theorem Route.der_step (h : Route p ε g) {z : ℂ} (hz : z ∈ D) (t : ℂ) :
    HasDerivAt (fun w => g (z + t * w)) (t • deriv g z) 0 := by
  exact (h.der hz).scomp_of_eq 0
    (by simpa using ((hasDerivAt_id' 0).const_mul t).const_add z)
    (by simp)

private theorem gain (h : Route p ε g) {z w : ℂ} (hz : z ∈ D)
    (hm : Set.MapsTo (fun v => z + w * v) D D) :
    Bill (fun v => reserve ε g (z + w * v))
      (reserve ε g z - ((‖w‖ * ‖deriv g z‖)^2 + ε^2 * ‖w‖^2)) := by
  let F := fun v => g (z + w * v) - 1
  have dF : DifferentiableOn ℂ F D :=
    (h.diff.comp (by fun_prop) hm).sub_const _
  have iF : Integrable (fun v : Circle => ‖F v‖^2) circleMeasure :=
    CAT.loop_integrable
      ((dF.continuousOn.comp_continuous (by fun_prop) (fun v => by simp)).norm.pow 2)
  have iW : Integrable (fun v : Circle => ‖z + w * (v : ℂ)‖^2) circleMeasure :=
    CAT.loop_integrable (by fun_prop)
  have step := matrix_growth dF
  have der : deriv F 0 = w • deriv g z := ((h.der_step hz w).sub_const 1).deriv
  rw [der, norm_smul, show F 0 = g z - 1 by simp [F]] at step
  have i₁ := (integrable_const (ε^2)).sub' iF
  have i₂ := ((integrable_const 1).sub' iW).const_mul (ε^2)
  refine ⟨i₁.add i₂, ?_⟩
  unfold reserve
  erw [integral_add i₁ i₂, integral_const_mul, integral_sub (integrable_const _) iF,
    integral_sub (integrable_const _) iW, orbit_second]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end

/-- Feasible walk state. -/
structure Safe (p : α → Fin d) (z : ℂ) (U : Mat (α × Fin d)) (H : Mat α) : Prop where
  param : z ∈ D
  half : ‖U - 1‖ ≤ 1/2
  link : Linked p U H

theorem Safe.root {p : α → Fin d} {z : ℂ} (hz : z ∈ D) : Safe p z 1 1 :=
  ⟨hz, by simp, Linked.one⟩

/-- The walk can make progress from any interior safe state, at mesh δ. -/
@[expose]
def Turns (p : α → Fin d) (g : ℂ → Mat α) (C c ε s δ : ℝ) : Prop :=
  ∀ z U H, Safe p z U H →
    ‖U - 1‖ ≤ 1/4 →
    ‖H - g z‖ ≤ s →
    ‖z‖ ≤ 1 - s →
    ∃ (q : ℂ) (S : Mat α) (h : Circle → Mat α),
      let u := fun v : Circle => up U (S ⊗ₖ stem d) ((δ : ℂ) * v)
      let y := fun v : Circle => z + q * v
      Phase S ∧ Set.MapsTo (fun v => z + q * v) D D ∧
      (∀ v, Safe p (y v) (u v) (h v)) ∧
      Bill (fun v => ‖u v - 1‖^2) (‖U - 1‖^2 + (C * δ)^2) ∧
      Bill (fun v => ‖h v - g (y v)‖^2) (‖H - g z‖^2 + (2*s*δ)^2) ∧
      Bill (fun v => reserve ε g (y v)) (reserve ε g z - c*δ^2)

private theorem diffUp (U R : Mat α) (δ : ℝ) :
    DifferentiableOn ℂ (fun v => up U R ((δ : ℂ)*v)) D := by
  have dv : DifferentiableOn ℂ (fun v => (δ : ℂ)*v) D := by fun_prop
  have hu := (up_diff U R).comp_differentiableOn dv
  exact hu

theorem walk (p : α → Fin d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ε s g}, Route p ε g → 0 < s →
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), Turns p g C c ε s δ := by
  obtain ⟨C,hC,e⟩ := excursion (α := α) d
  obtain ⟨c,hc,tan⟩ := tangent p
  refine ⟨C,c,hC,hc, ?_⟩
  intro ε s g hg hs
  have he := hg.pos
  obtain ⟨r,hr,r1,rC,rε⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C * r ≤ 1/4 ∧ ε⁻¹ * r ≤ s := by
    refine ⟨min 1 (min ((1/4) / C) (ε*s)), by positivity, min_le_left .., ?_, ?_⟩
    · rw [mul_comm, ← le_div_iff₀ hC]
      exact min_le_of_right_le (min_le_left ..)
    · rw [inv_mul_le_iff₀ he]
      exact min_le_of_right_le (min_le_right ..)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr),
    (small_steps (Mat α) 1 hr hs).filter_mono nhdsWithin_le_nhds] with δ hδ hδ' sm
  change 0 < δ at hδ
  change δ < r at hδ'
  intro z U H safe hU hgap hz
  obtain ⟨t,S,A,ht,t2,tg,phase,hS,hA,l⟩ := tan hg z safe.param
  let u := up U (S ⊗ₖ stem d)
  let h := up H A
  have step (w : ℂ) (hw : ‖w‖ < r) :
      ‖u w - U‖ ≤ C * ‖w‖ :=
    e U hU S hS w (hw.trans_le r1)
  have safe' (w : ℂ) (hw : ‖w‖ < r) :
      Safe p (z + t*w) (u w) (h w) := by
    refine ⟨?_, ?_, safe.link.mul (l.smul w).exp⟩
    · rw [mem_closedBall_zero_iff]
      have : ‖t*w‖ ≤ s := by
        rw [norm_mul]
        exact le_trans (by gcongr) rε
      linarith [norm_add_le z (t*w)]
    · have : ‖u w - U‖ ≤ 1/4 :=
        (step w hw).trans ((mul_le_mul_of_nonneg_left hw.le hC.le).trans rC)
      exact (norm_sub_le_norm_sub_add_norm_sub _ U _).trans (by linarith)
  have hw (v : Circle) : ‖(δ : ℂ) * v‖ = δ := by simp [abs_of_pos hδ]
  let q := t * (δ : ℂ)
  have map : Set.MapsTo (fun v => z + q * v) D D := by
    intro v hv
    dsimp [q]
    rw [mul_assoc]
    refine (safe' _ ?_).param
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
    exact (mul_le_of_le_one_right hδ.le (by simpa using hv)).trans_lt hδ'
  refine ⟨q, S, fun v => h ((δ : ℂ)*v), phase, map, fun v => ?_, ?_, ?_, ?_⟩
  · simpa only [q,mul_assoc] using safe' _ ((hw v).trans_lt hδ')
  · let X := fun v : ℂ => u ((δ : ℂ)*v) - 1
    have dX : DifferentiableOn ℂ X D :=
      (diffUp U (S ⊗ₖ stem d) δ).sub_const _
    rw [← show X 0 = U - 1 by simp [X,u]]
    refine risky (F := X) dX (fun v => ?_)
    simpa [X,u, abs_of_pos hδ] using! step _ ((hw v).trans_lt hδ')
  · let X := fun v : ℂ => h ((δ : ℂ)*v) - g (z + q*v)
    have dX : DifferentiableOn ℂ X D :=
      (diffUp H A δ).sub (hg.diff.comp (by fun_prop) map)
    rw [← show X 0 = H - g z by simp [X,h]]
    refine risky (F := X) dX (fun v => ?_)
    let W := fun w : ℂ => h w - g (z + t*w)
    have dW : DifferentiableOn ℂ W (ball 0 r) :=
      (up_diff _ _).differentiableOn.sub (hg.diff.comp (by fun_prop)
        (fun _ hr => (safe' _ (by simpa using hr)).param))
    have d0 : deriv W 0 = (H - g z) * A := by
      rw [sub_mul, tg]
      exact ((up_der H A).sub (hg.der_step safe.param t)).deriv
    have dn : ‖deriv W 0‖ ≤ s := by
      rw [d0]
      exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans hgap)
    have bound (w : ℂ) (hr : w ∈ ball 0 r) : ‖W w‖ ≤ 1 := by
      have sf := safe' w (by simpa using hr)
      have a := sf.link.smaller.trans sf.half
      have b := (hg.near _ sf.param).trans hg.lim
      rw [norm_sub_rev] at b
      exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans (by linarith)
    have st := sm W dW bound _ (hw v)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show ‖deriv W 0‖ + s ≤ 2*s by linarith) hδ.le)
    simpa [X, W, q, mul_assoc] using! st
  · rw [← t2]
    apply (gain hg safe.param map).weaken
    simp only [q,norm_mul,Complex.norm_real,Real.norm_of_nonneg hδ.le]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
