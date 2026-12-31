module

public import OAI.Probability.Langlands.Amal.AmalgamationAPI.Amalgamation
public import OAI.Probability.Langlands.Amal.Pure
public import OAI.Probability.Langlands.Amal.BridgeDescent
public import OAI.NumberTheory.Langlands.Law.Main
public import OAI.NumberTheory.Langlands.Law.Ladder
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.Transverse.Finite
import OAI.Probability.Langlands.Amal.Rigid
import OAI.Probability.Langlands.Amal.Supply
import OAI.Probability.Langlands.Amal.Replica
import OAI.Probability.Langlands.Amal.LiftLaw
import OAI.Probability.Langlands.Amal.Purify
import OAI.Probability.Langlands.Amal.Compress
import OAI.NumberTheory.Langlands.Transverse.Projects.Measured
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Synthesis of amalgamation
-/



noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

open Transverse

section Estimates

variable {C D : Ac.{0}} [Tensor C] [Tensor D] [Abel D] [Measured D] [TensorMeasured D]

theorem whisk_range (j : TFun C D) {X Y : C} (f : Mor X Y) (W : C) :
    (j.mul Y W).hom.push ((tRight (j W)).sub (j.map f).range) =
      (j.map (f ▷ₐ W)).range := by
  rw [(tRight_exact _).sub_range,← Mor.range_seq]
  change ((j.map f ▷ₐ j W) ≫ₐ _).range = _
  rw [j.mul_nat_right,(j.mul _ _).hom_epic.range_seq]

theorem whisk_ker (j : TFun C D) {X Y : C} (f : Mor X Y) (W : C) :
    (j.mul X W).hom.push ((tRight (j W)).sub (j.map f).ker) =
      (j.map (f ▷ₐ W)).ker := by
  rw [(tRight_exact _).sub_ker]
  change (j.mul X W).hom.push (j.map f ▷ₐ j W).ker = _
  rw [← (j.mul Y W).hom_monic.ker_seq (j.map f ▷ₐ j W),j.mul_nat_right,
    Mor.ker_seq,(j.mul _ _).hom_epic.push_pull]

theorem estimates (r : C → ℝ) : Compression.Estimates r := by
  constructor
  · intro D _ _ _ _ j hj X Y W Z hW f g y ε hg hf
    have h := hg.le_measuredImage j hj (j.map f).range
    unfold Length.rk at hf
    rw [min_eq_left hf,hW,mul_one,whisk_range,← Mor.range_seq,← j.map_seq] at h
    exact h
  · intro D _ _ _ _ j hj X Y W Z hW f g y ε hg hf
    have hlen : (len D).sb (j.map f).ker ≤ y := by
      rw [eq_sub_of_add_eq ((len D).ker_add_rk (j.map f)),hj]
      exact hf
    have h := hg.measuredKer j hj (j.map f).ker hlen
    rwa [hW,mul_one,whisk_ker] at h

end Estimates

variable [TensorLawAPI] [FiniteAPI] [ApproxAPI] [RankGenerationAPI] [Serre.Available.{0}]
variable [Law.AttainAPI] [Law.LadderAPI] [BridgeDescentAPI]

theorem core
    {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A] [LengthComplete A]
    [QLinear A] [AllLengths A]
    (W : World A) [LengthComplete W.B]
    (ha : BatteryRich A) (hb : BatterySequences W.B) (hs : HasSeed A)
    (he : W.j.External) (hd : SectionDescent W.j)
    {Λ : Type} [Countable Λ] (x : Tuple Λ W.B) (hx : len W.B x.obj = 1) :
    Supply W.j x := by
  obtain ⟨s,h⟩ := marked W he (Law.AttainAPI.attains hs ha) ha.sequences hb x hx
  have c (κ : Type) : Compression Λ κ A :=
    Compression.from_estimates (estimates _)
  exact Stock.supply h
    (Purify.purify W _ s.fixed_mass (lift_laws W))
    (c ℕ) (c Unit) (fun ν => s.rigid ha.sequences hs hd ν (c ℕ))

public theorem synthesis : AmalgamationAPI := by
  constructor
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ ha hb hs j hj he hd Λ _ x hx
  exact core (A := A) {B := B, j := j, scales := hj} ha hb hs he hd x hx

end OAI.Probability.Langlands.Amal
