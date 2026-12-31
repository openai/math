module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Voice
public import OAI.NumberTheory.Langlands.Stock.Step
import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankOps

/-!
# Passing zero-cost credit from a quoted price to a clearing price

P4 era-gallery arithmetic compatibility.
Here `P` records through specialization into the active wires (`f`) the
query on the receiver (`wire`), on finer and finer partition quotes.
Step-bank pledges are on the passive wire side.

Unlike a bounded credit estimate, zero-cost passes locally
through arbitrarily large *finite* partitions without
a uniform bound on expression length. This is why the raw
tatted certificate does not require such a bound.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Atrise

open Pair Stereo Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)] [Serre.Available.{0}]

variable {X Y : (U.ranked A).cat} {Z : Type} [GeneralizedBooleanAlgebra Z]

/-- Active clerk's criterion.

If `X,Y` are the actual passive queries and `P` is a quoted clause,
we can mark the clearing value over `z` at zero step-bank cost. -/
lemma solvent {B : Ac.{0}} [Abel B] [Measured B]
    {f : AF (U.ranked A).cat B} (hf : f.Scales 1)
    {W : B} (wire : Mor (f.obj (X ⊗ₒ Y)) W) {P : Z → Sb W}
    (raw : ∀ v, ∃ p, f.sub p = wire.pull (P v) ∧ stepBank U A p 0)
    {z : Z} {w : Sb W} (h : Heard P z w)
    {p} (reads : f.sub p = wire.pull w) : stepBank U A p 0 := by
  classical
  choose pay clears valued using raw
  let mic := Mic.sub hf (X ⊗ₒ Y)
  have cast : Heard pay z p := by
    rw [mic.heard, reads, show (fun v => f.sub (pay v)) = (fun v => wire.pull (P v)) from funext clears]
    unfold Heard
    have sm (s : Finset Z) : s.inf (fun v => wire.pull (P v)) = wire.pull (s.inf P) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.inf_empty, Finset.inf_empty, Mor.pull_top]
      | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, Mor.pull_inf, ih]
    simp_rw [sm]
    have cont : Continuous wire.pull := wire.continuous_pull
    exact (cont.tendsto w).comp h
  have costs (s : Finset Z) : stepBank U A (s.inf pay) 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.inf_empty]; exact stepBank.top
    | insert _ _ _ ih => rw [Finset.inf_insert]; exact (valued _).inf_zero ih
  exact stepBank.of_limit cast tendsto_const_nhds (.of_forall fun s => costs _)


variable {S : I → Store.{0}} {W : ∀ i, Stock (A i) (S i)} (h : ∀ i, (W i).F.Scales 1)

lemma quoted {P : ∀ i, Sb ((W i).F ((X ⊗ₒ Y).rep i))}
    (raw : ∀ᶠ i in U.f, ∃ p, (W i).F.sub p = P i ∧ RectApprox p 0) :
    ∃ p, (Stock.Step.functor U W h).sub p =
      (U.ranked fun i => (W i).C).sub ((Stock.Step.functor U W h).obj (X ⊗ₒ Y)) P ∧
      stepBank U A p 0 := by
  classical
  let q := fun i => if h : ∃ p, (W i).F.sub p = P i ∧ RectApprox p 0 then h.choose else ⊥
  have hq : ∀ᶠ i in U.f, (W i).F.sub (q i) = P i ∧ RectApprox (q i) 0 := by
    filter_upwards [raw] with i hi
    dsimp only [q]
    rw [dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨(U.ranked A).sub (X ⊗ₒ Y) q, ?_, stepBank.of_rep q (fun _ e => hq.mono
    fun i t d g => t.2 d (lt_trans e g))⟩
  refine ((U.ranked A).sendFamily_sub _ _ _ (U.pass_ranked _ h) _ _).trans ?_
  exact (U.ranked _).sub_congr_ae _ (hq.mono fun _ => And.left)


end OAI.NumberTheory.Langlands.LatticeModifications.Atrise
