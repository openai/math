module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmTilt
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.WireFee
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CompactSpan

/-!
# Phase representation of film prices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

open scoped Matrix Matrix.Norms.Elementwise
variable {c : Col}

omit [U.CI] [EnergyTheory.{0}] [LimAPI.{0,0,0}] in
private lemma eval_limit (t : Angle M U w) (x) {y : I → M.Sq w.channel} {g}
    (lim : Tendsto y U.f (𝓝 g)) :
    Tendsto (fun i => M.eval (y i) (M.square (t.probe i x))) U.f
      (𝓝 (M.eval g (M.square (Phase.probe t.p x)))) := by
  have pl (j) : Tendsto (fun i => t.probe i x j) U.f (𝓝 (Phase.probe t.p x j)) := by
    simpa only [one_smul] using!
      (t.follows.lim_scale j.1).smul ((t.follows.lim_phase j.1).const_smul (x j))
  have z : Tendsto (fun i => M.square (t.probe i x)) U.f (𝓝 (M.square (Phase.probe t.p x))) := by
    change Tendsto (fun i j k => t.probe i x j * star (t.probe i x k)) U.f
      (𝓝 (fun j k => Phase.probe t.p x j * star (Phase.probe t.p x k)))
    exact tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => (pl j).mul (pl k).star
  simp only [M.eval_apply]
  exact (M.tr.continuous_of_finiteDimensional.tendsto _).comp (lim.mul z)

lemma image {K} (hk : p.reg w c K) :
    ∃ g : M.Sq w.channel, ∀ (t : Angle M U w) (x),
      (p.film t c).deg K (probe 0 x) = M.eval g (M.square (Phase.probe t.p x)) := by
  obtain ⟨u,rfl,h⟩ := p.flash hk
  let obs : M.Sq w.channel →ₗ[ℝ] (Phase M w × (w.channel → ℝ) → ℝ) := {
    toFun := fun g v => M.eval g (M.square (Phase.probe v.1 v.2))
    map_add' := by intros; simp [M.add_eval]; rfl
    map_smul' := by intros; simp [M.smul_eval]; rfl
  }
  obtain ⟨y,e,g,lim⟩ := save_span (F := U.f) obs (fun i => a.pot (u i)) (by
    rintro ⟨s,x⟩
    exact ⟨_,(Match.tends (h.lift (still U s)) (probe 0 x)).congr
      (fun i => a.still_tip s x i (u i))⟩)
  refine ⟨g,fun t x => ?_⟩
  have val := eval_limit t x lim
  refine tendsto_nhds_unique ?_ val
  refine (Match.tends (h.lift t) (probe 0 x)).congr fun i => ?_
  let x' := fun j : w.channel => t.scale i j.1 * x j
  rw [a.ticket,show t.probe i x = Phase.probe (t.phase i) x' by
    funext j; exact (mul_smul ..).symm]
  exact congrFun (e i) (t.phase i,x')

lemma price_phase {K} (hk : p.reg w c K) (t : Angle M U w) (x) :
    (p.film t c).deg K (probe 0 x) = (p.film (still U t.p) c).deg K (probe 0 x) := by
  obtain ⟨g,h⟩ := p.image hk
  rw [h,h]; rfl

lemma money {K} (hk : p.reg w c K) :
    ∃ g : M.Sq w.channel, g.IsHermitian ∧ ∀ r x,
      (p.film (still U r) c).deg K (probe 0 x) = M.eval g (M.square (Phase.probe r x)) := by
  obtain ⟨g,h⟩ := p.image hk
  have k : (g + gᴴ).IsHermitian := by simp [Matrix.IsHermitian,add_comm]
  refine ⟨(2⁻¹ : ℝ) • (g + gᴴ), k.smul (star_trivial _), fun r x => ?_⟩
  rw [h,M.smul_eval,M.add_eval,LinearMap.smul_apply,LinearMap.add_apply,
    ← M.eval_conjTranspose, M.conjTranspose_square, smul_eq_mul,← two_mul,inv_mul_cancel_left₀]
  · rfl
  · norm_num

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
