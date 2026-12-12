module
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Paths

/-!
# A barrier estimate for moving frames

A submean inequality along simultaneous analytic steps transfers a boundary estimate to the
center of the disk when the frame stays sufficiently close to the identity.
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

/-- Abstract inputs for the Interpolation estimate. -/
structure Toll (p : α → Fin d) (g : ℂ → Mat α) (s B η : ℝ)
    (N : ℕ) (δ : ℝ) (e : ℕ → ℂ → Mat (α × Fin d) → ℝ) : Prop where
  crude {n z U H} : n ≤ N → Safe p z U H → e n z U ≤ η + B
  edge {n z U H} : n ≤ N → Safe p z U H →
    1 - s ≤ ‖z‖ → ‖H - g z‖ ≤ s → e n z U ≤ η
  step {z U H} (safe : Safe p z U H)
    {q : ℂ} (map : Set.MapsTo (fun v => z + q * v) D D)
    {S : Mat α} (phase : Phase S) (n : ℕ) :
    let fee := fun v : Circle =>
      e n (z + q * v) (up U (S ⊗ₖ stem d) ((δ : ℂ) * v))
    Integrable fee circleMeasure ∧
    e (n+1) z U ≤ ∫ v, fee v ∂circleMeasure

variable {p : α → Fin d} {g : ℂ → Mat α}
  {s B η C c ε : ℝ} {N : ℕ} {δ : ℝ}
  {e : ℕ → ℂ → Mat (α × Fin d) → ℝ}

private theorem barrier_aux (h : Turns p g C c ε s δ)
    (hg : Route p ε g) (hc : 0 < c) (hs : 0 < s) (hB : 0 ≤ B)
    (budget : N * δ^2 = ε) (toll : Toll p g s B η N δ e)
    {z : ℂ} (hz : z ∈ D) (center : g z = 1) :
    e N z 1 ≤ η + B * (2 * ((16*C^2+5) / c) * ε) := by
  let L := (16*C^2+5) / c
  have hL : 0 < L := by unfold L; positivity
  have he := hg.pos
  let time := fun n : ℕ => 1 - n * δ^2 / ε
  let score := fun n z (U : Mat (α × Fin d)) H =>
    time n + 16 * ‖U - 1‖^2 + (s^2)⁻¹ * ‖H - g z‖^2 + (L / ε) * reserve ε g z
  have bound (n : ℕ) (hn : n ≤ N) (z : ℂ) (U H) (safe : Safe p z U H) :
      e n z U ≤ η + B * score n z U H := by
    induction n generalizing z U H with
    | zero =>
      refine (toll.crude hn safe).trans (add_le_add le_rfl ?_)
      apply le_mul_of_one_le_right hB
      have hres := hg.reserve_nonneg safe.param
      simp [score,time, add_assoc]
      positivity
    | succ n ih =>
      by_cases hi : 1 ≤ score (n+1) z U H
      · exact (toll.crude hn safe).trans
          (add_le_add le_rfl (le_mul_of_one_le_right hB hi))
      have a0 : 0 ≤ time (n+1) := by
        refine sub_nonneg.mpr ((div_le_one he).mpr (le_trans ?_ budget.le))
        gcongr
      have a1 : 0 ≤ 16 * ‖U - 1‖^2 := by positivity
      have a2 : 0 ≤ (s^2)⁻¹ * ‖H - g z‖^2 := by positivity
      have a3 := mul_nonneg (div_nonneg hL.le he.le) (hg.reserve_nonneg safe.param)
      unfold score at hi
      have qtr : ‖U - 1‖ ≤ 1/4 :=
        le_of_sq_le_sq (by linarith) (by norm_num)
      have close : ‖H - g z‖ ≤ s := by
        apply le_of_sq_le_sq _ hs.le
        rw [← mul_one (s^2), ← inv_mul_le_iff₀ (sq_pos_of_pos hs)]
        linarith
      rcases le_total (1 - s) ‖z‖ with edge|room
      · exact (toll.edge hn safe edge close).trans
          (le_add_of_nonneg_right (mul_nonneg hB (by unfold score; linarith)))
      obtain ⟨q,S,m,phase,map,safe',risk,matchCost,progress⟩ :=
        h z U H safe qtr close room
      let u := fun v : Circle => up U (S ⊗ₖ stem d) ((δ : ℂ)*v)
      let y := fun v : Circle => z + q * v
      have step : Bill (fun v => score n (y v) (u v) (m v)) (score (n+1) z U H) := by
        have loss : δ^2/ε + 16 * (C*δ)^2 + 4*δ^2 ≤ (L/ε) * (c*δ^2) := by
          calc
            _ = ((16*C^2+4) * ε + 1) / ε * δ^2 := by field_simp; ring
            _ ≤ ((16*C^2+4) * 1 + 1) / ε * δ^2 := by
              gcongr
              exact hg.lim.trans (by norm_num)
            _ = _ := by unfold L; field_simp; ring
        refine (((Bill.const _).add (risk.mul (by norm_num : (0:ℝ) ≤ 16))).add
          (matchCost.mul (by positivity : 0 ≤ (s^2)⁻¹)) |>.add
          (progress.mul (by positivity : 0 ≤ L/ε))).weaken ?_
        have mcost : (s^2)⁻¹ * (2*s*δ)^2 = 4*δ^2 := by field_simp; ring
        unfold score time
        push_cast
        simp only [div_eq_mul_inv] at loss ⊢
        linarith only [loss, mcost]
      obtain ⟨i,sub⟩ := toll.step safe map phase n
      have r := (Bill.const η).add (step.mul hB)
      exact le_trans sub ((integral_mono i r.1 (fun v =>
        ih (by omega) _ _ _ (safe' v))).trans r.2)
  refine (bound N le_rfl z 1 1 (Safe.root hz)).trans ?_
  have fin : time N = 0 := by simp [time,budget,he.ne']
  gcongr
  simp [score, fin, center]
  refine (mul_le_mul_of_nonneg_left (reserve_le _) (show 0 ≤ L/ε by positivity)).trans ?_
  change _ ≤ 2 * L * ε
  exact le_of_eq (by field_simp)

/-- DiskExit estimate. Take N kinetic turns, total energy budget ε.
Start at any z with g(z)=1. The initial toll is small. -/
theorem barrier (p : α → Fin d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ε s g}, Route p ε g → 0 < s →
      ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ N * δ^2 = ε ∧
        ∀ {B η e}, 0 ≤ B → Toll p g s B η N δ e →
          ∀ z ∈ D, g z = 1 →
            e N z 1 ≤ η + B * (K * ε) := by
  obtain ⟨C,c,_,hc,w⟩ := walk p
  refine ⟨2 * ((16*C^2+5) / c), by positivity, ?_⟩
  intro ε s g hg hs
  have he := hg.pos
  let mesh := fun n : ℕ => Real.sqrt (ε / n)
  have pos : ∀ᶠ n in atTop, 0 < mesh n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold mesh
    positivity
  have small : Tendsto mesh atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, pos⟩
    simpa only [Real.sqrt_zero] using
      (tendsto_const_nhds.div_atTop (a := ε) tendsto_natCast_atTop_atTop).sqrt
  obtain ⟨n,hn,tw⟩ := ((eventually_gt_atTop 0).and
    (small.eventually (w hg hs))).exists
  have eqn : n * mesh n ^ 2 = ε := by
    unfold mesh
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨n,mesh n,by unfold mesh; positivity,eqn, ?_⟩
  intro B η e hB t z hz hz'
  exact barrier_aux tw hg hc hs hB eqn t hz hz'

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
