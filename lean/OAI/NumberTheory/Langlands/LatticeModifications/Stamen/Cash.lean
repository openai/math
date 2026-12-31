module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Paid.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-! Reading a cube voucher -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open Sweep DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane Probe
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {U : Studio ι} {L : Lab ι} {m : Seal.Mode} {K : Heart} {d : ℕ}
    {σ : Lab.Stencil Unit ι}

open Cache

variable {g : U.Gauge L m K} (r : g.Ready)
    {p : U.test.Packet} {v : U.seed.Obj} (live : U.roll.live v p)
    {x z : (hall U L m).C.Obj}
    {C : Type} (mask : C)

lemma paid_of_cash (w : Row C (hall U L m).C.Obj) (due : Row C K.C)
    (a : w.src ⟶ gen U L m v)
    (load : Mor (g.view (U.roll.obj v p)) due.src)
    (cash : ∃ i : w.map (g.atEye p) ≅ due.map g.Y.up,
      i.hom.src = (g.atEye p).map a ≫ (r.step v p live).hom ≫ g.Y.up.map load)
    (j : x ⟶ gen U L m v) (f : x ⟶ z)
    (h : ∃ (b : x ⟶ w.src) (k : z ≅ w.tgt), j = b ≫ a ∧ f ≫ k.hom = b ≫ w.cash mask) :
    Paid r live j f (load ≫ₐ due.cash mask) := by
  obtain ⟨i,e⟩ := cash
  obtain ⟨b,k,rfl,map⟩ := h
  refine ⟨(g.atEye p).mapIso k ≪≫ Row.tgtIso i,?_⟩
  change _ ≫ (g.atEye p).map k.hom ≫ i.hom.tgt = _ ≫ _ ≫ g.Y.up.map (load ≫ due.cash mask)
  erw [← Functor.map_comp_assoc,map,Functor.map_comp_assoc, i.hom.comm mask,e,
    Functor.map_comp_assoc, Functor.map_comp, Category.assoc, Category.assoc]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
