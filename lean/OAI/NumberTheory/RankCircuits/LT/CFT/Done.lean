module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Sharp
public import OAI.NumberTheory.RankCircuits.LT.CFT.Flag
public import OAI.NumberTheory.RankCircuits.LT.CFT.Tri
public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Box
public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Done
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Base
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Dirichlet
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Law

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

attribute [local instance] doneGust

private lemma hasse [Ells]
    {K : Type} [Field K] [NumberField K]
    {L : Type} [Field L] [NumberField L]
    (t : Flight K L)
    (x : Kˣ) (e : ∃ y, t.NAU y = Ade.diagU x) : ∃ y, t.NU y = x := by
  obtain ⟨_,c,_,_,_,h⟩ := ready (Pennon.flag t)
  obtain ⟨y,ey⟩ := e
  exact h.hasse c x y ey

theorem doneGlobal [Ells] : Global where
  isOpenMap := row_sum_open
  hasseIdele := hasse
  hasse t := raw_bridge t (hasse t)
  normCharacter t := by
    obtain ⟨_,_,_,_,_,h⟩ := ready (Pennon.flag t)
    exact h.character
  trivial χ c f := stop χ (cold χ c f)
  dirichlet := dirichlet
  artin tc a χ c f := by
    obtain ⟨θ,c,m,h⟩ := law a χ c f tc
    exact ⟨θ,c,f.subset m,h⟩
  tri := tri
