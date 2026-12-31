module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Rider
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Looking

/-! # Read on strict seeds -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

namespace Licence.Watch

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {S : Test ι} {G : Graph}
    {M : Metal} {R : Roll G S.Packet M.C.Obj}
    {C : DGCat.{0}} [Stable C]
    {p : (ι → ℂ) → Price C.triCat} {g h : G.Rep C.Obj}
    (w : Watch d M R p g)

def changeSeeds (j : h ≅ g) : Watch d M R p h :=
  ⟨w.view, w.display,
    w.frame.ofIso (Graph.Rep.isoPost j (w.view.h ⋙ S.observe M.C))⟩

end Licence.Watch

namespace Bonus.Port.Rider
open Licence FullTest Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
    {m : Seal.Mode} {e : P.Extension}
    {z : P.Sibling m e} (r : P.Rider s π z) {Y : Mint P.heart}

abbrev Reader (Y : Mint P.heart) :=
  Watch (S := (stock P π).testL) (P.F.degrees s) Y.metal
    ((FullTest.rollLL P π).post Y.up) (P.A.sec m).P.price r.seeds

def limit (w : r.Reader Y) : P.MonitorL s Y π z :=
  (w.pre P.inclL).changeSeeds r.link.symm

theorem limit_iso (w : r.Reader Y) (i x h) :
    ((r.limit w).iso i x h).hom =
      (w.seen x).map (r.link.inv.app i) ≫
        (w.iso (P.inclL.obj i) x h).hom := rfl

end Bonus.Port.Rider

end OAI.NumberTheory.Langlands.LatticeModifications
