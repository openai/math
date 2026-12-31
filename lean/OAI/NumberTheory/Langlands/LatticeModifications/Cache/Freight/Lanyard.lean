module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Channel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cord
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Respool

/-! Cord windlass gives level neutral roads between equal-width and equal-mass swells. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


open Cuisine Tube

variable {s : PIT.Station I} {L : Lamps M} {x : Qty}
variable {m : I → Marker} {R : Region M}

structure Even (s : PIT.Station I) (L : Lamps M) (x : Qty) (m : I → Marker)
    {p q} (f : Tape M p q) : Prop where
  level : Level s x m p q
  neutral : f.Neutral s L

theorem sack_unit (Y) : Sack.Load (M := M) s Y 0 (.unit _) where
  width := by
    refine ⟨0, .const s.F.supports_zero, .of_forall fun _ _ => ?_⟩
    change deg (undeg 0) = 0 ∧ (undeg 0).width = 0
    simp [Tokens.width_empty]
  reserve := .of_forall fun _ => by simp
  bound := ⟨1,.of_forall fun _ => by simp⟩

theorem cord_road (k : Aboard s L) (w : s.F.White x)
    {a b} {c Y} (j : Sack.Windlass s x c Y R (Sack.Cord s m x c) a b) :
    ∃ r : Road a.box b.box, r.All (Even s L x m) ∧ roadUses s.U R r := by
  induction j with
  | step f _ _ x _ _ y l =>
    refine ⟨.atom f, ?_, l.uses⟩
    exact show Even .. from
      ⟨⟨_,_,_,⟨x.marked (),w,x.hasMass⟩,⟨y.marked (),w,y.hasMass⟩,l.fees⟩,
       (Tape.neutral_unit s L (fun i => (k.furnished i).toGood) _).mp
          (l.keeps k (sack_unit _) (by simpa using w)).1⟩
  | symm _ ih =>
    obtain ⟨r,u,v⟩ := ih
    exact ⟨r.symm,u,v⟩
  | trans _ _ ih jh =>
    obtain ⟨r,u,v⟩ := ih
    obtain ⟨t,v',u'⟩ := jh
    exact ⟨r.trans t,⟨u,v'⟩,⟨v,u'⟩⟩

theorem lanyard (k : Aboard s L) (law : HorizontalLaw s M)
    (ink : s.Inked m) (bank : BankZone s.U R)
    {p q y z c} (h : Swell M s x p y m c) (g : Swell M s x q z m c) :
    ∃ r : Road p q, r.All (Even s L x m) ∧ roadUses s.U R r :=
  cord_road k h.white (law.cord_empty ink bank h.marked h.mass rfl g.marked g.mass rfl)
