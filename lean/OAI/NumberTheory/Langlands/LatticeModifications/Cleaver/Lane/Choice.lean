module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Invoice
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX

/-! # Admissible invoices exist -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


variable {U : UFrame I} {g : Gear d}

theorem seed_rep (h : Shuttle.Hinged w.hedge w.viewer)
    {a b : w.Seed} (f : a ⟶ b) (e : f ≠ 0) :
    ∃ σ, Represents σ f := by
  obtain ⟨σ,s⟩ := gleam_exists h (Shuttle.Yard.forward e) f
  exact ⟨σ, s.mono fun _ k => Eq.symm k⟩

theorem choice_stationary
    (h : g.OK U) {a b : TripLog w x y c j d} (u : a ⟶ b)
    (σ : SeedRun a b) (e : Represents σ u.s.s)
    {f} (hf : Tokened (a := live a) (b := live b) u.x f) :
    Choice U g u (invoice a b σ f (g.move u.s.x)) :=
  .inr ⟨σ,f,_,e,hf,⟨h.go _,h.records _⟩,MX.Same.refl _,rfl⟩

theorem choice_hits
    (h : g.OK U) (hinge : Shuttle.Hinged w.hedge w.viewer)
    {a b : TripLog w x y c j d} (u : a ⟶ b) :
    ∃ m, Choice U g u m := by
  by_cases e : u.s.s = 0
  · exact ⟨fun _ => 0,.inl ⟨e,fun _ => rfl⟩⟩
  obtain ⟨σ,k⟩ := seed_rep hinge _ e
  let p := (active x y j).edict.program
  exact ⟨_,choice_stationary h u σ k ⟨p.go_rep _,p.arrow_rep _⟩⟩

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
