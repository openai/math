module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.VectorCriterion
public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.CostRules
import OAI.NumberTheory.Transcendence.TensorRate.Blocks
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth

/-!
## Individual thermal-price rules

Backing for *Arithmetic estimates* A.1. Augments the API in
`Schanuel.ThermalPrice`, `PadicSchanuel.LocalWeights`.

Solution module (keep out of TR).

Includes adaptations as indicated; see source modules also for credits.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost (width_nonneg)
open scoped Matrix Classical Kronecker

variable {X Y Z I : Type} {s : Finset Plane} {t : ℝ}
variable {F : Type} [Field F]

section Local

-- Adapts Schanuel.ThermalPrice.Profile (`cold_right`)
/-- Cutting to the acting leg is enough for the local operator rule:
kernel of the enlarged map is a restriction of the old kernel. -/
lemma add_spectator [Finite X] [Finite Y] [Finite Z] [DecidableEq Z]
    (L : Layout Plane X) (N : Layout Plane Y) (R : Layout Plane Z) (M : Matrix X Y F) :
    (L.prod N).Res (vec M) ((L.prod R).prod (N.prod R)) (vec (M ⊗ₖ (1 : Matrix Z Z F))) := by
  let out := (L.prod R).prod (N.prod R)
  have l : out.Local R (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have r : out.Local R (fun p => p.2.2) := fun _ _ _ h => h.2.2
  have e : out.Local (L.prod N) (fun p => (p.1.1, p.2.1)) := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  unfold vec
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  exact Layout.res_pull_mul (vec M) e (Layout.pure_eq l r)

/-- Kernel criterion for a single-site action, with spectator. -/
lemma kernel_pure [Finite X] [Finite Y] [Finite Z] [DecidableEq Z]
    (a : Plane) (R : Layout Plane Z) (M : Matrix X Y F) :
    (((Layout.atom a X).prod R).prod ((Layout.atom a Y).prod R)).Pure
      (vec (M ⊗ₖ (1 : Matrix Z Z F))) := by
  have h : ((Layout.atom a X).prod (Layout.atom a Y)).At a (vec M) :=
    fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))
  exact h.pure.res (add_spectator ..)

end Local

section Direct

theorem direct_inf [Finite X] [Nonempty X] [Fintype I] (P : Thermal t)
    (hs : s.Nonempty) {L : Layout Plane X} (hL : L.supp ⊆ s)
    {x : I → X → ℂ} (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x) :
    OAI.NumberTheory.Transcendence.TensorRate.SoftEq (width s + t/2) (P.ρ L (∑ i, x i)) (fun i => P.ρ L (x i)) := by
  rw [OAI.NumberTheory.Transcendence.TensorRate.SoftEq, ite_eq_left (add_pos_of_nonneg_of_pos (width_nonneg s) (half_pos P.tpos))]
  exact P.direct h hs hL

-- As Schanuel.ThermalPrice.DirectSum (`project`)
/-- Direct rule even at width zero. -/
theorem direct_fin [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] [Finite X] [Nonempty X] [Fintype I] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t)
    (hs : s.Nonempty) {L : Layout Plane X} (hL : L.supp ⊆ s)
    {x : I → X → F} (h : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.RespectsBlockDecomposition s L x) :
    OAI.NumberTheory.Transcendence.TensorRate.SoftEq (width s) (P.ρ L (∑ i, x i)) (fun i => P.ρ L (x i)) := by
  unfold OAI.NumberTheory.Transcendence.TensorRate.SoftEq
  split
  · exact P.direct h hs hL ‹_›
  · have hw : width s = 0 := le_antisymm (not_lt.mp ‹_›) (width_nonneg s)
    rcases isEmpty_or_nonempty I with he | hn
    · simp [P.zero]
    intro b
    refine ⟨fun hsum => ⟨(P.nonneg ..).trans hsum, fun i => le_trans ?_ hsum⟩, fun h => ?_⟩
    · obtain ⟨a,ha⟩ := hs
      have hr : OAI.NumberTheory.Transcendence.TensorRate.Reads L x a := fun _ _ _ _ h₁ h₂ he => h a ha _ _ _ _ he h₁ h₂
      obtain ⟨d,hd,reads⟩ := hr.decode
      let m (k : X) : F := if d k = i then 1 else 0
      have hm : L.At a m := by intro k l he; simp [m, hd k l he]
      have e j k : m k * x j k = if j = i then x j k else 0 := by
        by_cases z : x j k = 0
        · simp [z]
        simp [m, reads j k z]
      change P.ρ L (x i) ≤ _
      rw [show x i = fun k => m k * (∑ j, x j) k by ext; simp [Finset.mul_sum, e]]
      exact P.mask hm.pure (fun k => by unfold m; split <;> simp) _
    · simpa [hw] using P.sum_le hs hL h.2

end Direct

section Move

variable (X) [Fintype X] [Nonempty X] [Fintype Z]

-- Adapts Tensor.Price.Basic (`supply_wire`), IteratedPeriods/.../Coin/Basic (`OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorSupplyBound.of_pure`)
private lemma batch_move (R : Layout Plane Z) (a b : Plane) :
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorSupplyBound (((Layout.atom a X).prod R).prod ((Layout.atom b X).prod R))
      (vec (1 : Matrix (X × Z) (X × Z) F)) (dist a b * bits X) := by
  let W := Wires.single a b X
  have hc : @Fintype.card W.E W.finE = 1 :=
    @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
  let L := ((Layout.atom a X).prod R).prod ((Layout.atom b X).prod R)
  refine ⟨insert 0 L.finite_supp.toFinset, Finset.insert_nonempty ..,
    fun i hi => Finset.mem_insert_of_mem (L.finite_supp.mem_toFinset.mpr hi),
    W.cost, Unit, inferInstance, fun _ => vec 1, fun _ => W,
    ?_, by simp, fun _ => ⟨le_rfl, ?_⟩⟩
  · have hW : W.cost = dist a b * bits X := by
      change (∑ _ : W.E, dist a b * bits X) = _
      rw [Finset.sum_const, Finset.card_univ, hc, one_nsmul]
    simp [hW, bits]
  · rw [← Matrix.one_kronecker_one]
    apply Layout.Res.trans _ (add_spectator ..)
    let f (p : X × X) : W.Index := fun _ => p
    have h : (Layout.wire a b X).Local W.layout f := fun _ _ _ h _ => h
    rw [show vec (1 : Matrix X X F) = W.tensor F ∘ f by
      funext y
      change vec (1 : Matrix X X F) y = ∏ _ : W.E, wire X F y
      rw [Finset.prod_const, Finset.card_univ, hc, pow_one]
      simp [vec, Matrix.one_apply, wire]]
    exact Layout.res_pull _ h

/-- Moving a leg of a nonarchimedean thermal tensor. Like
`OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log_move_leg`, but no need for the field to contain
a copy of the complexes. Apply in both directions.
-/
lemma move_fin [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t) [Nonempty Z] (R : Layout Plane Z) (a b : Plane) (x) :
    P.ρ ((Layout.atom a X).prod R) x ≤
      2 ^ (dist a b * bits X) * P.ρ ((Layout.atom b X).prod R) x := by
  simpa using P.batch (batch_move X R a b) x

end Move

theorem heatLaws : HeatLaws where
  kernel_pure := @kernel_pure
  direct_inf := @direct_inf
  direct_fin := @direct_fin
  move_fin := @move_fin

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
