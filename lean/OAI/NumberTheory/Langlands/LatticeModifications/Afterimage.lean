module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Garnish
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.MassBasic

/-!
Year-bracket shadows, receipt independence.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory DG
open scoped Ac

lemma Mint.Good.escrows {H : Heart} {A : Mint H} {r} (a : A.Good r) :
    A.lift.Faithful := by
  refine a.exact.faithful_iff.mpr fun X h => ?_
  have k : A.metal.price.mass (A.lift X).1 = 0 :=
    A.metal.price.mass_of_isZero ((Limits.IsZero.iff_id_eq_zero _).mpr h)
  rw [a.mass] at k
  exact len_faithful H.C X ((mul_eq_zero.mp k).resolve_left a.pos.ne')

lemma Mint.Good.escrows_up {H : Heart} {A : Mint H} {r} (a : A.Good r) :
    A.up.Faithful where
  map_injective e := a.escrows (Mor.unheart_inj e)

namespace Rees
open Peak PIT Supply Lab Wall
variable {r : Roster} {S : Wall.Shape r}
    {I : Type} {B : Machine I} {x y : Pod S B}
    {v : Arena S B} {p : Duo x y v}
    {P : High v} {R : Crown v} {w : Kiosk B}


/-- Growth comparison on every lit bracket, plus lit kiosk packets even
outside aisle margin provided they are live at the peak. -/
structure Kiosk.Luminous (w : Kiosk B) (p : Duo x y v) (P : High v) (R : Crown v) : Prop where
  fits : p.Fits
  reads : P.Reads R (v.turret.station v.wharf.st) v.head
  across {f g m} :
    Lit (v.turret.station v.wharf.st) v.head f →
    Lit (v.turret.station v.wharf.st) v.head g →
    f.tag = g.tag →
    P.pass false f g m
  packet (s : w.Seed) (X : x.edict.Packet) (Y : y.edict.Packet) (j : ℚ) :
    let b := Bracket.upper p (w.lot x y s X Y) j
    v.head.Live b.tag → Lit (v.turret.station v.wharf.st) v.head b

namespace Kiosk

theorem luminous {a : v.Bids} {z : Stamp B}
    (links : p.Links a) (ready : w.Ready p) (sibling : w.Sibling (v := v) z)
    (credit : w.Credit (x := x) (y := y) a P R) :
    w.Luminous p P R := by
  have c : w.Facade p z a P R := ⟨ready,sibling,credit,links⟩
  exact ⟨ready.fits, credit.reads, c.resonance.across,
    fun s X Y _ u => (c.face (a := ⟨s,X,Y⟩) u).source⟩

end Kiosk


variable [Serre.Available.{0}] {H : Heart} {K : Type}
    {b : Bourse x y H K} {h : ℚ}

lemma Bourse.Valid.on_base {p : Duo x y v}
    (g : b.Valid p P R) (j : Window h)
    {a d} (ha : Bracket.Open p h a) (hd : Bracket.Open p h d)
    {f k} (hf : b.Earns p P h a d f) (hk : b.Earns p P h a d k)
    (e : b.base.map f = b.base.map k) :
    (b.delta j).map f = (b.delta j).map k :=
  g.joint j ⟨a,ha⟩ fun l =>
    (g.natural j l (a := ⟨a,ha⟩) (d := ⟨d,hd⟩) ⟨f,hf⟩).symm.trans <|
    (congrArg (· ≫ₐ _) e).trans
      (g.natural j l (a := ⟨a,ha⟩) (d := ⟨d,hd⟩) ⟨k,hk⟩)

namespace Kiosk

variable {A : Mint H} {i : Peak.Side} {d : Deck (passive x y i)}
    {j : Window h} {s : w.Source A b.base ((p.C+1)*h) i d}

theorem Oxygen.other (a : A.Good 1) (g : b.Valid p P R)
    (k : w.Cover p P h i d) (e : Pays b s)
    (u : Oxygen A b j s)
    {X Y : (w.rack x y ((p.C+1)*h) i d).trip}
    (f : X ⟶ Y) {m}
    (n : b.Earns p P h (packet X) (packet Y) m)
    (z : (((w.rack x y ((p.C+1)*h) i d).reify _).obj s.pref).map f ≫
      (s.receipt.iso Y).hom = (s.receipt.iso X).hom ≫ A.up.map (b.base.map m)) :
    (((w.rack x y ((p.C+1)*h) i d).glance _).obj u.pack).map f ≫
      (u.receipt.iso Y).hom = (u.receipt.iso X).hom ≫ A.up.map ((b.delta j).map m) := by
  obtain ⟨m',r⟩ := s.hits X Y f
  have t : b.Earns p P h (packet X) (packet Y) m' :=
    ⟨e _ _ _ _ r,k.2 X Y f m' (s.witness X Y f m' r)⟩
  have := a.escrows_up
  have p : b.base.map m = b.base.map m' := A.up.map_injective
    ((cancel_epi _).mp (z.symm.trans (s.receipt.square X Y f m' r)))
  rw [g.on_base j (k.1 X) (k.1 Y) n t p]
  exact u.receipt.square X Y f m' r

end Kiosk
end Rees
end OAI.NumberTheory.Langlands.LatticeModifications
