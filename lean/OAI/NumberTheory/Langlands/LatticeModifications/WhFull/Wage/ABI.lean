module
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Rider

/-!
## Reading horizontal records at loose seeds (LL)

Interface on top of Wage's warrant for strict seeds (SL). Here redemption
at a loose seed goes through **any** gilt edge to a strict one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Emission PIT Supply Filter FullTest Licence

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
section
variable {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
  {c : Seal.Mode} {e : P.Extension} {z : P.Sibling c e} {Y : Mint P.heart}

abbrev watchLL (R : P.Rider s π z) (Y : Mint P.heart) :=
  Watch (S := (stock P π).testL)
    (P.F.degrees s) Y.metal ((rollLL P π).post Y.up)
    (P.A.sec c).P.price R.seeds

abbrev readerLL (R : P.Rider s π z) (w : watchLL R Y) (i : P.VL) : Reader P c :=
  ⟨true, Y, R.seeds.obj i, (stock P π).PacketL, (stock P π).testL.rank,
    (rollLL P π).live i, fun x => P.plateL i x.val, w.seen, w.iso i⟩

/-- Component of the Rider alignment. -/
abbrev anchorLL (R : P.Rider s π z) (j : P.V) :
    R.seeds.obj (P.inclL.obj j) ≅ P.earned c j :=
  Graph.Rep.isoAt R.link j

end

open Topology in
abbrev UnitLimit (P : Bonus.Port K T) (i : P.VL) :=
  Tendsto (fun t => (P.M.bench t).rank (i.val.aux t)) P.U.f (𝓝 1)

structure Vendor (P : Bonus.Port K T) (s : ℕ → ℕ) : Prop where
  pad (i : P.VL) : ∃ j : P.V, ∃ f : P.EdgeL i (P.inclL.obj j), Gilt P f
  ordinary {i j} (f : P.EdgeL i j) (g : Gilt P f) : UnitLimit P i ↔ UnitLimit P j
  gilt {π : (I → Tokens) → Prop} {c : Seal.Mode} {e : P.Extension} {z : P.Sibling c e}
      (R : P.Rider s π z) (a : (stock P π).Arsenal s) (cert : e.Certified)
      {i j} (f : P.EdgeL i (P.inclL.obj j)) (g : Gilt P f) :
    ∃ γ : R.seeds.obj i ≅ P.earned c j,
      γ.hom = R.seeds.map f ≫ (anchorLL R j).hom ∧
      ∀ {Y} (w : watchLL R Y), Y.Good 1 → (readerLL R w i).Warranted (P.key j) γ
  strict {π : (I → Tokens) → Prop} {c : Seal.Mode} {e : P.Extension} {z : P.Sibling c e}
      (R : P.Rider s π z) (a : (stock P π).Arsenal s) (cert : e.Certified)
      (j : P.V) {Y} (w : watchLL R Y) (y : Y.Good 1) :
    (readerLL R w (P.inclL.obj j)).Warranted (P.key j) (anchorLL R j)

class VendorLaw : Prop where
  vendor {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) : Vendor P s

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
end
