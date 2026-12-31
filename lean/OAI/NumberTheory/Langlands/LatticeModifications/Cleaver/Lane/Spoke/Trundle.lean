module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Spoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Carriage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Choice

/-! # From positive payments to Source -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open Peak PIT Lab Wall Rees Kiosk Cache.Freight Filter
open _root_.CategoryTheory DG

namespace Lane
variable {r : Roster} {S : Shape r} {I : Type} {M : Machine I}
variable {w : Kiosk M} {x y : Pod S M} {c : ℚ}
variable {j : Peak.Side} {d : Deck (passive x y j)}


namespace Spoke
variable {h : Heart} {A : Mint h} {H : Hedge M} {g : Gear d}
variable (s : Spoke w x y c j A H g)

@[instance_reducible]
def pref : Bay w x y c j d ⥤ Diag (active x y j).test.T.bar A.metal.C :=
  (s.charge.sound.winds s.burnished).functor

abbrev round : TripLog w x y c j d ⥤ A.metal.C.Obj :=
  ((w.rack x y c j d).reify A.metal.C).obj s.pref

theorem multi : Trip.Multi s.round :=
  strand (w.rack x y c j d) _ (s.charge.sound.winds s.burnished)

theorem turn_seed (a b : TripLog w x y c j d) (u : a ⟶ b) (σ : SeedRun a b)
    (r : Represents σ u.s.s) :
    s.round.map u = s.turn a b (s.charge.sound.edge a.s b.s σ u.s.x) u.x :=
  rotating (w.rack x y c j d) _ s.pref u _
    (s.charge.sound.lift_edge s.burnished a.s b.s σ u.s (r.mono fun _ h => Eq.symm h))

variable {s} {V : Track (Lots (x := x) (y := y)) h.C}
@[instance_reducible]
def Voucher.source (q : s.Voucher V) : w.Source A V c j d where
  pref := s.pref
  multi := s.multi
  chosen _ _ := Choice H.st.U g
  hits _ _ := choice_hits s.charge.ok s.charge.hinge
  witness _ _ _ _ := Choice.witness
  receipt := {
    iso := q.iso
    square a b u m h := by
      rcases h with ⟨z,n⟩|⟨σ,f,k,r,t,v,e,rfl⟩
      · have zm : V.map m = 0 := by
          rw [show m = fun _ => 0 from funext n]
          exact q.zero a b
        rw [zm, s.multi.zero_of_s u z]
        simp
      · exact (congrArg (· ≫ (q.iso b).hom) (s.turn_seed _ _ _ _ r)).trans
          (q.travels _ _ _ _ _ _ _ t v e rfl)
    }

end Spoke
end Lane
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
