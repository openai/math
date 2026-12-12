module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume

/-!
# PP maximum principle helpers

Adapts Schanuel.Disk.Maximum (modified code), allowing general
domains.
For generators, found already at this generality in Presentation/MetricFlow
(`Gen.dsh_total`).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation

section

variable {I K J : Type} [Fintype K]

lemma cdot {N : Type} [TopologicalSpace N] {s : Set N}
    {M : N → Matrix I K ℂ} {A : N → Matrix K J ℂ}
    (h : ∀ i j, ContinuousOn (fun z => M z i j) s)
    (g : ∀ i j, ContinuousOn (fun z => A z i j) s) (i j) :
    ContinuousOn (fun z => (M z * A z) i j) s :=
  continuousOn_finsetSum _ (fun _ _ => (h _ _).mul (g _ _))

lemma ddot {s : Set ℂ}
    {M : ℂ → Matrix I K ℂ} {A : ℂ → Matrix K J ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) s)
    (g : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) s) (i j) :
    DifferentiableOn ℂ (fun z => (M z * A z) i j) s :=
  DifferentiableOn.fun_sum (fun _ _ => (h _ _).mul (g _ _))

end

variable {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (b : VolumeData)

theorem dsh_push {s : Set ℂ} {M : ℂ → Matrix Y X ℂ}
    (hc : ∀ i j, ContinuousOn (fun z => M z i j) s)
    (hd : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) (interior s))
    (hs : ∀ z, Surj (M z)) :
    SubharmonicLimit (fun z => (p.push (M z) (hs z)).total b) s := by
  classical
  simp only [PP.total, PP.push_cond, sub_eq_add_neg]
  refine SubharmonicLimit.add_const ?_ (-(p.cond.total b))
  let R : ℂ → Matrix (p.K ⊕ Y) (p.K ⊕ X) ℂ := fun z => Matrix.fromBlocks 1 0 0 (M z)
  exact Gen.dsh_total b p.portLayout (M := fun z => R z * p.gen.mat)
    (fun z => (p.push (M z) (hs z)).gen.surj)
    (cdot (by rintro (_|_) (_|_) <;> first | exact continuousOn_const | exact hc _ _)
      (fun _ _ => continuousOn_const))
    (ddot (by rintro (_|_) (_|_) <;> first | exact differentiableOn_const _ | exact hd _ _)
      (fun _ _ => differentiableOn_const _))

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.DigitBand
