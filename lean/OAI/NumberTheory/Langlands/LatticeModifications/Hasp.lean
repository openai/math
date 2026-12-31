module

public import OAI.NumberTheory.Langlands.LatticeModifications.FastenLaw.Fasten
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.HallKit

/-! # Fixture proofs via overlays and wide palette -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications
open PIT _root_.CategoryTheory Filter Cache DG

variable {I : Type} {C : Type} [Category.{0} C] [Preadditive C]

namespace PIT
variable {M : Machine I} {H : Hedge M}

theorem Hedge.Shelters.fixture {A : Graph} {u : A.Map H.grove.graph}
    {X : H.grove.graph.Rep C}
    (h : H.Shelters X u) : Fixture H.grove X u where
  resolves := h.resolves
  zigzag v := by
    obtain ⟨i,b,e,f,a,t,c,s,l,r⟩ := h.reach v
    refine ⟨i, .trans _ b _ (.rel _ _ ⟨e,l,t,?_⟩) (.symm _ _ (.rel _ _ ⟨f,r,s,?_⟩))⟩
    · refine tendsto_const_nhds.congr' (.of_forall fun j => ?_)
      exact (sub_eq_zero.mpr (congrArg (M.bench j).rank (congrFun a j))).symm
    · refine tendsto_const_nhds.congr' (.of_forall fun j => ?_)
      exact (sub_eq_zero.mpr (congrArg (M.bench j).rank (congrFun c j))).symm

theorem Grove.Green.solvent_row {D : Type} [AddCommGroup D]
    {eff : D → Prop} {X : (H.grove.seeds eff).Rep C}
    (h : H.grove.Green X) (d) : H.Solvent (X.row d) :=
  let ⟨_,c,t⟩ := h.turnip
  ⟨h.basic,h.soil,h.plants d,_,c d,t⟩

end PIT

namespace Emission

variable {K : Ac.{0}} [Tensor K] {x : Lot K I}


theorem Lot.Varied.fixture (v : x.Varied) {X : x.grove.graph.Rep C}
    (p : x.grove.Plants X) : Fixture x.grove X x.includeGraph where
  resolves := v.equivCore.resolves p
  zigzag i := by
    obtain ⟨j,h⟩ := v.matchCore i
    obtain ⟨e⟩ := h.exchange v
    refine ⟨j, .symm _ _ (.rel _ _ ⟨e.thru, ?_,h.width.symm,?_⟩)⟩
    · change IsIso (p.iso (i := x.includeGraph.obj j)
        (j := i) v.basic.coherent e).hom
      infer_instance
    · exact tendsto_const_nhds.congr' (h.rank.mono fun _ k =>
        (sub_eq_zero.mpr k).symm)

end Emission

open Emission

-- Control projection reductions across stage/hedge wrappers
set_option backward.isDefEq.lazyProjDelta false in
theorem hasp [EdenLaw] : FastenLaw where
  core a w c :=
    let ⟨_,b⟩ := a
    Lot.Varied.fixture ⟨w,b.hedge_basic⟩ ((b.green c).plants 0)
  overlay := @fun _ _ _ _ _ U x _ _ _ _ _ _ _ a b j cf k c =>
    let t := (x.stage U).retains a.decks b.decks j cf
      (.of_forall fun _ _ _ _ _ _ _ => trivial)
    (k.shelters t a.hedge_soil.role ((b.green c).solvent_row 0)).fixture

end OAI.NumberTheory.Langlands.LatticeModifications
