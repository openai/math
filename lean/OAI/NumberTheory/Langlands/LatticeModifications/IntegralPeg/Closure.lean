module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Rule
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Spots
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Occurrence
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Readout

import OAI.NumberTheory.Langlands.LatticeModifications.StampGeo
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Thread
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Light
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Origin
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.CupolaProof
import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Product
import OAI.NumberTheory.Langlands.AG.Concrete.DescentClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureLang
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.General.GeneralClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SingleTopProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure

/-! Integrated degree of carried classes. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
open _root_.CategoryTheory AG Space
open scoped AG.Concrete LatticeModifications.Concrete

theorem cyc_integral (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E] :
    Spotted p k n E ∧ ∃ _ : Good (pt k), Readout p k n E ∧
      (∀ σ w, Occurrence p k n E σ w) ∧
      (∀ (σ : Equiv.Perm E) (w : List (Step n E))
        (a t l : ℕ) (x : pt k ⟶ marked p k σ w),
        MarkRange w a t l → marked.MapsBounded x a → Branch (uBranch.project t l x)) ∧
      Rule k p n E := by
  have := chowField k p
  let G : Wall.Savanna := { p, k }
  have : MarkerIntegralAPI p k n E := Concrete.General.activateMarkerIntegralAPI G n E
  have : DropHomotopy p k n E := Concrete.General.activateDrop G n E
  have := singleTop p k n E
  have := cupola p k n E
  have := J.allValid
  have : uBranch.Refinery p k n E := Concrete.General.activateRefinery G n E
  have : uBranch.RiseLaw p k n E := Concrete.General.activateRiseLaw G n E
  refine ⟨spotted, inferInstance, readout p k n E, fun σ w => occurrence p k n E σ w,
    fun _ _ _ _ _ x r hx => uBranch.project_branch r hx (closed x),
    { peg_top := peg_top
      peg_span := ?_
      peg_raise := fun py _ _ _ r hx e y => peg_raise py r hx e y
      carry_degree := fun σ _ l _ _ _ _ ha => carry_degree σ l ha
      tally_carry := fun σ _ l _ per α => tally_carry σ l per α
      insert_degree := fun _ _ _ _ _ _ ha hb => ha.thenAs (hb.base _) _
      product := product }⟩
  intro σ w rank neu
  refine (origin p k rank neu).mono ?_
  rintro l ⟨a,t,x,r,hx⟩ Y py
  exact peg_span_here rank r hx py

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
