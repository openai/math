module

public import OAI.Yamabe.Clutching.NormalizedTransition
public import OAI.Yamabe.Manifolds.Bundle.LineSubbundle
public import OAI.Yamabe.Monopole.AdjointFactors
import OAI.Yamabe.Clutching.LineCriterion
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Monopole.SmoothHomotopy
import OAI.Yamabe.Monopole.QuaternionConnected
import Mathlib.Topology.Homotopy.Path

namespace OAI

/-! A projective section lets us delete a tag coordinate. -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

open Monopole

venue X E4
variable {w : RadialChart X} {S : Bundle X Spin4} {B B' : Bundle X SpinGaugeGroup} {n : Fin 3 → ℤ}

private def power (k : ℤ) : C(Sp1, Sp1) :=
  ⟨fun q => q ^ (-k), (smooth_id.gzpow (-k) (n := ⊤)).continuous⟩

omit [Model X E4] [MeasurableSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
private theorem nullPower (h : HasClutchDegrees w S B n) (i : Fin 3)
    (hl : (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle) :
    (power (n i)).Nullhomotopic := by
  have hp : w.Presents (B.adjointGaugeBundle.push (AdjointGaugeGroup.adNode i))
      (AdjointGaugeGroup.adNode i ∘ AdjointGaugeGroup.proj ∘ transition n) :=
    HasTransition.push h.adj (AdjointGaugeGroup.adNode i)
  refine lineTest w _ hp ?_ hl
  intro q v
  rw [Function.comp_apply, Function.comp_apply, AdjointGaugeGroup.adNode_proj,
    transition, Function.comp_apply, GaugeGroup.adNode_proj]
  rfl

private def zeroComponent (n : Fin 3 → ℤ) (i : Fin 3) (j : Fin 3) : ℤ :=
  if j = i then 0 else n j

private theorem smooth_null_power (k : ℤ) (h : (power k).Nullhomotopic) :
    ∃ H : ℝ × Sp1 → Sp1,
      Smooth ⊤ H ∧ (∀ q, H (0,q) = q ^ (-k)) ∧ ∀ q, H (1,q) = 1 := by
  obtain ⟨a, ha⟩ := h
  have hone : (power k).Homotopic (.const _ 1) :=
    ha.trans (ContinuousMap.homotopic_const_iff.mpr (PathConnectedSpace.joined _ _))
  obtain ⟨G⟩ := hone
  obtain ⟨H, hH, h₀, h₁⟩ :=
    Sp1.smooth_homotopy_sp1 (n := ⊤) (smooth_id.gzpow (-k)) (smooth_const (y := (1 : Sp1)))
      G.continuous G.map_zero_left G.map_one_left
  exact ⟨H, hH, h₀ _ le_rfl, h₁ _ le_rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
private theorem erased (h : HasClutchDegrees w S B n) (i : Fin 3)
    (hl : (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle) :
    HasClutchDegrees w S B (zeroComponent n i) := by
  obtain ⟨H, hH, h₀, h₁⟩ := smooth_null_power _ (nullPower h i hl)
  let F (p : ℝ × Sp1) : CoveringGaugeGroup :=
    CoveringGaugeGroup.mk (fun j => if j = i then H p else p.2 ^ (-(n j))) 1
  have hF : Smooth ⊤ F := by
    refine CoveringGaugeGroup.smooth_iff.mpr ⟨fun j => ?_, smooth_const⟩
    change Smooth ⊤ (fun p => if j = i then H p else p.2 ^ (-(n j)))
    by_cases hj : j = i
    · simp only [ite_eq_left hj]
      exact hH
    · simp only [ite_eq_right hj]
      exact smooth_snd.gzpow _
  obtain ⟨P, hB, hp⟩ := h
  refine ⟨P, hB, w.presents_homotopic hp (GaugeGroup.proj.smooth.comp hF) ?_ ?_⟩
  · intro q
    refine congrArg GaugeGroup.proj (congrArg (fun g => CoveringGaugeGroup.mk g 1) (funext fun j => ?_))
    by_cases hj : j = i
    · rw [ite_eq_left hj, hj, h₀]
    · rw [ite_eq_right hj]
  · intro q
    refine congrArg GaugeGroup.proj (congrArg (fun g => CoveringGaugeGroup.mk g 1) (funext fun j => ?_))
    by_cases hj : j = i
    · rw [ite_eq_left hj, h₁, zeroComponent, ite_eq_left hj, neg_zero, zpow_zero]
    · rw [ite_eq_right hj, zeroComponent, ite_eq_right hj]

variable [Boundaryless X] [CompactSpace X] {o : Orientation X}

theorem HasClutchDegrees.eq_zero (h : HasClutchDegrees w S B n) (hp : w.Positive o)
    (hB : B.Regular ⊤) (i : Fin 3)
    (hl : (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle) :
    n i = 0 := by
  have he := ofTriple_injective ((h.charge_eq hp hB).symm.trans
    ((erased h i hl).charge_eq hp hB))
  exact (congrFun he i).trans (ite_eq_left rfl)

end Yamabe.Clutching.Classification

end

end

end OAI
