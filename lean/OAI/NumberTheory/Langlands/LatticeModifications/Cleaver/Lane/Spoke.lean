module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Charge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Strand

/-! # From positive payments to Source: interface -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


variable (w x y c j) in
structure Spoke {h : Heart} (A : Mint h) (H : Hedge M) (g : Gear d) where
  charge : Charge w x y c j H g
  ρ : H.grove.graph.Rep (Diag (active x y j).test.T.bar A.metal.C)
  burnished : Burnished w.viewer ρ
namespace Spoke
variable {h : Heart} {A : Mint h} {H : Hedge M} {g : Gear d}
variable (s : Spoke w x y c j A H g)

variable (a b : TripLog w x y c j d)

abbrev vertex := s.charge.kick.obj a.s

abbrev view (a : TripLog w x y c j d) :=
  ((active x y j).test.curtain.view A.metal.C).obj (s.ρ.obj (s.vertex a))

abbrev spot := (s.view a).obj (live a)

abbrev turn (e : H.grove.edge (s.vertex a) (s.vertex b))
    (f : live a ⟶ live b) : s.spot a ⟶ s.spot b :=
  doubleStep ((active x y j).test.curtain.view A.metal.C) (s.ρ.map e) f

structure Voucher (V : Track (Lots (x := x) (y := y)) h.C) where
  zero (a b : TripLog w x y c j d) :
    V.map (x := packet a) (y := packet b) (fun _ => 0) = 0
  iso (a : TripLog w x y c j d) : s.spot a ≅ A.up.obj (V.obj (packet a))
  travels (a b : TripLog w x y c j d) (u : a ⟶ b) (σ : SeedRun a b) (f k)
    (e : H.grove.edge (s.vertex a) (s.vertex b)) :
    Tokened (a := live a) (b := live b) u.x f →
    Tokened (d.f.map u.s.x) k →
    MX.Same H.st.U k (g.move u.s.x) →
    e.shoot = relay a.s b.s σ.shoot (g.move u.s.x) →
    s.turn a b e u.x ≫ (iso b).hom =
      (iso a).hom ≫ A.up.map (V.map (invoice a b σ f k))

end Spoke
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
