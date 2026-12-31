module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Choice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Teacup
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

/-! # Cleft tape protocol

Can sip, and can witness every static bill move.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}


variable {U V : UFrame I} {d : Deck x} {e : Deck y}
variable {g : Gear d} {k : Gear e}

theorem choice_both
    (hinge : Shuttle.Hinged w.hedge w.viewer) (hg : g.OK U) (hk : k.OK V)
    (i j : (w.pan c d e).trip) (f : i ⟶ j) :
    ∃ m, Choice U (j := .Y) g ((w.cup c d e).map f) m ∧
      Choice V (j := .X) k ((w.saucer c d e).map f) m := by
  by_cases h : f.s.s = 0
  · exact ⟨fun _ => 0,.inl ⟨h,fun _ => rfl⟩,.inl ⟨h,fun _ => rfl⟩⟩
  obtain ⟨σ,hs⟩ := seed_rep hinge _ h
  exact ⟨_,choice_stationary hg ((w.cup c d e).map f) (f := k.move f.x) σ hs ⟨hk.go f.x, hk.records f.x⟩,
    choice_stationary hk ((w.saucer c d e).map f) (f := g.move f.s.x) σ hs ⟨hg.go f.s.x,hg.records f.s.x⟩⟩

theorem choice_admits (hk : k.OK V)
    (a : e.Line) (high : Twins.High w e c a)
    {z z' : Gate w x c} (f : z ⟶ z') (m) (h : TapeFor (e.f.obj a) f m) :
    Choice V (j := .X) k ((Twins.slice x a high).map f) m := by
  obtain ⟨σ,p,s,u,v,rfl⟩ := h
  have t : Tokened (e.f.map (𝟙 a)) (.id _ _) := by
    rw [e.f.map_id]
    exact ⟨.id _, y.edict.program.arrow_id _⟩
  exact .inr ⟨σ,p,_,s,⟨u,v⟩, t,(hk.id _).symm,rfl⟩

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
