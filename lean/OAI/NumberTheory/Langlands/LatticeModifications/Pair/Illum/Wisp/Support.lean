module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp.Comparison
import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling.Counting
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon

/-! # Supplies of Wisp -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp

open DG _root_.CategoryTheory Supply PIT Emission Bonus FullTest
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {c : Seal.Mode} {D₀ : Tale.Dress f U F c}
  (g : Pattern D₀)

local notation "P" => port g

theorem supplies [PaintLawLL] {p s d} (age : D₀.y.Age U p s d F D₀.m) :
    Supplies g s := by
  have := ZenithLaw.proved
  refine ⟨(PaintLawLL.launch P age).2, ?_⟩
  intro e cert z i j u
  obtain ⟨b,b_eq⟩ := cert.enlarge u
  exact ⟨b,b_eq,(z.counts (ZenithLaw.polished age).toProduction cert.toAccounted).old u b b_eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Wisp
