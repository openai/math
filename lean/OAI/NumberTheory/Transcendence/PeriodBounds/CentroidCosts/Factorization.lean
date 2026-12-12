module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.Factor
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ElementaryActions
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationMaps
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.DeterminantCost
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm

/-!
# Factoring matrix motions

The determinant bounds give an asymptotic scale for each motion. After rescaling,
we apply the displacement estimate to the resulting asymptotically flat matrix.
The field may have a dense value group.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter Topology Matrix OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m}

-- As in TensorArrays.Color Fleck.smul.
open scoped Matrix.Norms.L2Operator in
public theorem ValuationType.On.scale_op {f : ValuationType} {A B : Type} [Fintype A] [Fintype B]
    {M : Matrix A B ℂ} {L : ℝ} (h : f.On M L) (c : ℂ) :
    f.On (c • M) (f.v c * L) := by
  classical
  cases f
  · rw [ValuationType.on_arch, norm_smul]
    exact mul_le_mul_of_nonneg_left (ValuationType.on_arch.mp h) (norm_nonneg _)
  · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.smul h c

public theorem AdmissibleGate.Limited.scale_lim {A B : Frame ι} {M : Mats A B}
    {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) {s : ℝ}
    (lim : Tendsto (fun i => m.t i * Real.log (m.v (c i))) m.U (𝓝 s))
    (h : AdmissibleGate.Limited m M) :
    AdmissibleGate.Limited m (X := A) (Y := B) (fun i => c i • M i) := by
  obtain ⟨L,h⟩ := h
  refine ⟨s+1+L, ?_⟩
  filter_upwards [lim.eventually (ge_mem_nhds (lt_add_one s)), h] with i hi g
  rw [add_div, Real.exp_add]
  exact (g.scale_op _).mono (mul_le_mul_of_nonneg_right
    ((Real.log_le_iff_le_exp (m.v.pos (hc i))).mp ((le_div_iff₀' (m.t_pos i)).mpr hi))
    (Real.exp_pos _).le)

namespace Mov

public theorem common_limit (g : Mov X Y) :
    ∃ L : ℝ, ∀ᶠ i in m.U, m.fire.On (g.mat i) (Real.exp (L / m.t i)) ∧
      m.fire.On (g.back i) (Real.exp (L / m.t i)) := by
  obtain ⟨a,ha⟩ := g.bounded
  obtain ⟨b,hb⟩ := g.bounded'
  refine ⟨max a b, ?_⟩
  filter_upwards [ha,hb] with i ai bi
  have ht := m.t_pos i
  exact ⟨ai.mono (by gcongr; exact le_max_left ..), bi.mono (by gcongr; exact le_max_right ..)⟩

open VolumeComparison
private theorem tide_limit (g : Mov X X) :
    ∃ s : ℝ, Tendsto (fun i => tide m.fire (m.t i) (g.mat i)) m.U (𝓝 s) := by
  obtain ⟨L,h⟩ := g.common_limit
  have h' : ∀ᶠ i in m.U, tide m.fire (m.t i) (g.mat i) ∈ Set.Icc (-L) L :=
    h.mono fun i hi => abs_le.mp (abs_tide_le _ (m.t_pos i) hi.1 (g.forward i) hi.2)
  obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := -L) (b := L)).ultrafilter_le_nhds'
    (m.U.map (fun i => tide m.fire (m.t i) (g.mat i))) h'
  exact ⟨s, hs⟩

variable [DisplacementTheory]

private theorem iso_factor (g : Mov X X) :
    ∃ s h, g.IsFactor s h := by
  obtain ⟨s,hs⟩ := g.tide_limit
  let c := m.cash s
  have hc : ∀ i, c i ≠ 0 := m.cash_ne s
  have k : ∀ i, c i ∈ m.K := m.cash_mem s
  have l : Tendsto (fun i => m.t i * Real.log (m.v ((c i)⁻¹))) m.U (𝓝 (-s)) := by
    simpa only [map_inv₀, Real.log_inv, mul_neg] using (m.tendsto_cash s).neg
  let scaled : Mov X X := {
    mat := fun i => (c i)⁻¹ • g.mat i
    back := fun i => c i • g.back i
    forward := by intro; simp [smul_smul, hc]
    backward := by intro; simp [smul_smul, hc]
    field := fun i => (g.field i).csmul (inv_mem (k i))
    field' := fun i => (g.field' i).csmul (k i)
    bounded := g.bounded.scale_lim (fun i => inv_ne_zero (hc i)) l
    bounded' := g.bounded'.scale_lim hc (m.tendsto_cash s) }
  have h : scaled.Flat := by
    have lim := l.add hs
    rw [neg_add_cancel] at lim
    refine lim.congr fun i => ?_
    change _ = m.t i * Real.log (m.v (((c i)⁻¹ • g.mat i).det)) / (Fintype.card (X i))
    have ne : (g.mat i).det ≠ 0 := (hereGL g i).det_ne_zero
    rw [det_smul, map_mul, map_pow, Real.log_mul (pow_ne_zero _
      (m.v.ne_zero (inv_ne_zero (hc i)))) (m.v.ne_zero ne), Real.log_pow, tide]
    field_simp
  refine ⟨s, scaled.toAdmissibleGate h, c, fun i => ⟨hc _, k _, ?_⟩, m.tendsto_cash s⟩
  exact (smul_inv_smul₀ (hc i) _).symm

public theorem factor_spec (g : Mov X Y) :
    g.IsFactor g.factor.1 g.factor.2 := by
  let p : AdmissibleGate X Y := .perm fun i => Fintype.equivOfCardEq (g.card_eq i)
  let p' : Mov X Y := .perm fun i => Fintype.equivOfCardEq (g.card_eq i)
  have ex : ∃ s h, g.IsFactor s h := by
    obtain ⟨s,h,c,hc,lim⟩ := iso_factor (g.seq p'.inv)
    refine ⟨s, h.seq p, c, fun i => ⟨(hc i).1, (hc i).2.1, ?_⟩, lim⟩
    change g.mat i = c i • (p.mat i * h.mat i)
    rw [← Matrix.mul_smul, ← (hc i).2.2]
    change _ = p.mat i * (p.back i * g.mat i)
    rw [← Matrix.mul_assoc, p.forward, Matrix.one_mul]
  rw [factor, dite_eq_left ex]
  exact ex.choose_spec.choose_spec

end Mov
end OAI.NumberTheory.Transcendence.PeriodBounds
