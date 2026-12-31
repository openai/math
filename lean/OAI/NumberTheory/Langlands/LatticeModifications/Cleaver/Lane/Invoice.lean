module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane

/-! # Cleft tapes

On the active deck allow any representative, on the static deck
anything agreeing with the gear motion. (Thus raw identity moves are
accepted.) Full seeds including compatibility with catch.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}

variable (w x y c) in
abbrev TripLog (j : Peak.Side) (d : Deck (passive x y j)) :=
  (w.rack x y c j d).trip

variable (a b : TripLog w x y c j d)

abbrev live (a : TripLog w x y c j d) : (active x y j).edict.Packet := a.x

abbrev still (a : TripLog w x y c j d) : (passive x y j).edict.Packet := d.f.obj a.s.x

abbrev SeedRun := w.hedge.Arrow a.s.s.grain b.s.s.grain
abbrev Run := MX M (live a).val.box (live b).val.box
abbrev Idle := MX M (still a).val.box (still b).val.box

def invoice (σ : SeedRun a b) (f : Run a b) (k : Idle a b) :
    Lots (packet a) (packet b) :=
  match j with
  | .Y => product x y σ (still a) (still b) (live a) (live b) k f
  | .X => product x y σ (live a) (live b) (still a) (still b) f k

def Tokened {a b : x.edict.Packet} (u : a ⟶ b) (f : MX M a.val.box b.val.box) :=
  x.edict.program.Go false a.val b.val f ∧ x.edict.program.arrow a b f = u

variable {a b}

def Choice (U : UFrame I) (g : Gear d) (u : a ⟶ b) (m : Lots (packet a) (packet b)) :=
  (u.s.s = 0 ∧ ∀ i, m i = 0) ∨
  ∃ σ f k, Represents σ u.s.s ∧
    Tokened (a := live a) (b := live b) u.x f ∧
    Tokened (d.f.map u.s.x) k ∧
    k.Same U (g.move u.s.x) ∧ invoice a b σ f k = m

theorem Choice.witness {U} {g : Gear d} {u : a ⟶ b} {m}
    (h : Choice U g u m) : Witness a b u m := by
  rcases h with h|⟨σ,f,k,e,⟨p,q⟩,⟨v,w⟩,_,rfl⟩
  · cases j <;> exact Or.inl h
  · cases j
    · exact Or.inr ⟨σ,f,k,e,p,q,v,w,rfl⟩
    · exact Or.inr ⟨σ,k,f,e,v,w,p,q,rfl⟩

end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
