module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.ColdLimit
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.DeckInvariance
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SeriesInterpolation
public import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.Attainment
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.DeficitPropagation
import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.ExplicitBound
import OAI.NumberTheory.Transcendence.VolumeComparison.GaussNorm.LiftedSum

/-!
# The interpolation seams

Breeze from PrismCut (Poisson) and Listen (interpolation).
Frost from Watch (generic phases) and Listen.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox PriceSelection
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

attribute [local instance] primes_fact

variable {v : RPlace} {t : ℝ} {W : J → ℝ}

-- Explicit comparison now shared with Reprise (PriceSelection.Sharpen).
private theorem viaListen [Listen] (z : Slip F v t) (h : ℝ)
    (hw : ∀ j, s.h v (z.1.comp i) j < W j)
    {x} (hx : ∀ j, ‖x j‖ = rad e W j)
    {L : ℝ}
    (upper : ∀ u : J → completedAt v, (∀ j, ‖u j‖ = 1) →
      z.2.ρ (berth M X h) (fun a => eval z.1 (x * u) (vec T.board a)) ≤
        Real.exp (L + (h + t*(infinity v/2))*breadth X)) :
    T.Signal h z W L := by
  intro L' hL
  filter_upwards [inkSlope L L' (inkLossAux (berth M X h) v t) hL] with l hl
  intro b hb
  have g := sharpen T z.1 z.2 h hw hx upper hb
  rw [breadth_pi,Fintype.card_fin]
  linear_combination g + hl

public theorem Breeze.of_prerequisites [Listen] : Breeze where
  lifted T _ z h W hw _ upper := by
    refine ⟨viaListen T z h hw (norm_tint _ _ 1) ?_, prismCut T z h hw upper⟩
    intro u hu
    let θ j : Circle := ⟨u j, by change dist (u j) 0 = 1; rw [dist_zero_right,hu]⟩
    rw [show tint _ _ 1 * u = tint _ _ θ by
      funext j
      simp only [Pi.mul_apply,tint,Pi.one_apply,Circle.coe_one,mul_one]
      rfl]
    refine (Real.le_exp_log _).trans (Real.exp_le_exp.mpr ?_)
    have g := upper θ
    rw [air,pulse,water_eq,Dock.air.half,sub_le_iff_le_add] at g
    exact g

open GaussNorm

-- Flow as in GaussNorm/CoverSelection (turns trick).
private theorem viaSwirl [Listen] (watch : Watch) [PadicSchanuel.LocalWeights.HasFullValueGroup] {p : Nat.Primes}
    (g : Fountain p.val) (z : Slip F p t) (h : ℝ)
    (hw : ∀ j, s.h p (z.1.comp i) j < W j)
    {slot : J → ℕ} (hinj : Function.Injective slot) {wind : J → ℕ+}
    {x : J → ℂ_[p.val]} (hx : ∀ j, ‖x j‖ = rad e W j) :
    T.Signal h z W (T.pulse (rink g) z.1 z.2 (g.swirl slot wind x) h) := by
  refine viaListen T z h hw hx ?_
  intro (u : J → ℂ_[p.val]) hu
  choose w hw' using fun j => IsAlgClosed.exists_pow_nat_eq (u j) (wind j).property
  let c n a := term (z.1 : F →+* ℂ_[p.val]) x (vec T.board a) n
  let m (n : J → ℤ) j := ((wind j : ℕ) : ℤ) * n j
  have ub := ((flow (watch.1 g slot hinj) c m).2 z.2 (berth M X h)).upper w (fun j => by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one (wind j).property.ne',
      ← norm_pow,hw',one_pow]
    exact hu j)
  rw [pulse,water_eq,(rink g).half,sub_add_cancel]
  refine le_trans ?_ (Real.le_exp_log _)
  have lo : (fun a => eval z.1 (x * u) (vec T.board a)) = run c m w := by
    funext a
    simp [eval,term,run,c,mon,← hw',m,mul_zpow,Finset.prod_mul_distrib,zpow_mul,mul_assoc]
    rfl
  have hi : vec (((rink g).port z.1 (g.swirl slot wind x)).evalM T.board) =
      lift c m g.deluge ((WithAbs.equiv _).symm ∘ g.phase ∘ slot) := by
    funext a
    simp [Dock.port,vec,Port.evalM_apply,eval,term,lift,
      Fountain.swirl,c,m,mon,mul_zpow,Finset.prod_mul_distrib,zpow_mul,mul_assoc]
  rw [lo,hi]
  exact ub

public theorem Frost.of_prerequisites [Listen] (watch : Watch) : Frost where
  echo T _ _ _ g z h _ hw _ hinj _ _ hx _ := viaSwirl T watch g z h hw hinj hx

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
