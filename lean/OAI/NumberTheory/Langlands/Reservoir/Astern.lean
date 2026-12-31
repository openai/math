module
public import OAI.NumberTheory.Langlands.Reservoir.River.Boat
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock
public import OAI.NumberTheory.Langlands.Price.Mass
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.Brew
public import OAI.NumberTheory.Langlands.Wires.Window

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open LatticeModifications PIT DG Filter
variable {I D : Type} [AddCommGroup D] {R : River I} {b : R.Boat}
  {H : Hedge b.M} {eff : D → Prop}

local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff

open _root_.CategoryTheory

open Depths Bench Thread
variable [Serre.Available.{0}] [Brew] {v : Skiff I D} (x : v.Trim H)
local notation "B" => H.st.U.brew R.P



variable {C : TriCat.{0}}

structure Astern (k : H.Oar) (y : (G).Rep C) (t : ℝ) (Q : Price C) (K : ℝ) where
  L : AF (Win (B).C t) C.ac
  short {X Y Z} {f : Mor X Y} {g : Mor Y Z} : ShortExactA f g →
    C.tri (L.map f).untri (L.map g).untri
  narrow (X) : Q.Icc (-1/8) (1/8) (C.unpack (L X))
  mass (X) : Q.mass (C.unpack (L X)) ≤ K / t * len _ X
  seat (X) : C.unpack (L ((B).W.panel t X)) ≅ x.beam y X
  line (X Y) (f : Arr X Y) :
    (L.map ((B).W.paneCoeff le_rfl ((U).bmat R.P X Y f))).untri ≫ (seat Y).hom =
    (seat X).hom ≫ x.ply k.clear y X Y (k.move f) (k.secure f)

end OAI.NumberTheory.Langlands.Reservoir
