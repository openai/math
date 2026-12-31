module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corr.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Recipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Corr.Braids
public import OAI.NumberTheory.Langlands.LatticeModifications.View
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReadingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG
open scoped AG.Concrete LatticeModifications.Concrete
open Corr Step

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

structure ExchangeTheorem : Prop where
  -- setup
  orientation : ChainOrientationLaws p k n E
  normalization : PanelNormalization p k n E
  proper : PairProper p k n E
  acyclic : JetAcyclic p k n E
  splicing : SpliceRule p k n E
  -- evaluation on linear approximations
  evaluation : ViewTheorem p k n E
  -- fixed point formula and matrix calculus
  localization : Fix.LocalizationTheorem p k n E
  -- exchange
  crossing : CrossingLaws p k n E
  recipe : ExchangeRecipe p k n E
  adjacent (u : List (Step n E)) {x y : Step n E} (v : List (Step n E))
    (hx : x.rank = 1) (hy : y.rank = 1) :
    (cross p k u x y v).HasDegree 0 ∧
    ∀ a b, loc (cross p k u x y v) b a = if b = swapIdx u x y v a then 1 else 0
  braid {u v : List (Step n E)} {α β : Corr p k u v} {σ} :
    Braid α σ → Braid β σ → α = β

/-- Exchange theorem. -/
theorem exchange_theorem : ExchangeTheorem p k n E := by
  exact {
    orientation := inferInstance
    normalization := inferInstance
    proper := inferInstance

    acyclic := inferInstance
    splicing := Concrete.splicing ..
    evaluation := Concrete.evaluation ..
    localization := Concrete.localization p k n E
    crossing := inferInstance
    recipe := Concrete.recipe ..
    adjacent u _ _ v hx hy := ⟨cross_degree u v hx hy,loc_cross u v hx hy⟩
    braid := Braid.unique }

end OAI.NumberTheory.Langlands.LatticeModifications
