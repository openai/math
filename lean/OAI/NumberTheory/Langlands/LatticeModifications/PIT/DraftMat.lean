module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.ReleaseAuth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Writing active columns as matrices from the bare unit

With support. Also score singleton columns after auxiliary
twists of the unit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

def MatCover (r : (M.bench i).S.Region) {p q}
    (f : Mat (M.R i) (M.bench i).A p q) :=
  ∀ j k, (M.bench i).s.Supports r (f.at j k).arr

namespace Machine

variable (M) (i : I)

local notation "one" => tUnit (M.N i)

abbrev seed := Pkt.atom (0 : Grade) one

def germ : IsoA one (M.wire i (M.seed i)) :=
  (M.cap_isIso i one).iso

theorem write_col {p} (f : (M.bench i).Arr (M.wire i (M.seed i)) (M.wire i p))
    {r} (h : (M.bench i).s.Supports r f) :
    ∃ m : Mat (M.R i) (M.bench i).A (M.seed i) p,
      MatCover r m ∧ M.fire i m = f := by
  let g (j : p.idx) : Car (M.R i) (M.bench i).A (p.term j).g one (p.term j).aux :=
    Car.mk ((M.bench i).F.map (M.cap i one) ≫ₐ f ≫ₐ (M.bench i).F.map (M.off i p j))
  let m : Mat (M.R i) (M.bench i).A (M.seed i) p :=
    fun _ j => (g j).regrade (sub_zero _).symm
  refine ⟨m, ?_, ?_⟩
  · have reg {X Y a b} (c : Car (M.R i) (M.bench i).A a X Y) (e : a = b)
        (v : (M.bench i).s.Supports r c.arr) :
        (M.bench i).s.Supports r (c.regrade e).arr := by subst b; exact v
    intro _ j
    exact reg (g j) _ (((M.bench i).s.supports_passive ..).seq
      (h.seq ((M.bench i).s.supports_passive ..)))
  refine ((M.bench i).F.iso (M.germ i)).hom_isIso.cancel_left.mp ?_
  refine ((M.bench i).F.mapBipro (M.wireBipro i p)).ext_in fun j => ?_
  change ((M.bench i).F.map (M.cap i one) ≫ₐ _) ≫ₐ (M.bench i).F.map (M.off i p j) =
    _ ≫ₐ (M.bench i).F.map (M.off i p j)
  rw [Mor.seq_assoc,M.cap_fire_off,Mor.seq_assoc]
  change (((g j).regrade _).regrade _).arr = _
  rw [Car.regrade_regrade,Car.regrade_rfl]
  rfl

section aux

/-- Include a word as an atom with unit auxiliary. -/
def cradle (Y : Tokens) (x : Atom (M.N i) Grade)
    (e : deg Y = x.g) (u : IsoA one x.aux) :
    Mor (M.V i Y) (M.base i x) :=
  ((congrArg (M.R i).v e).rec (aid _) : Mor (M.V i Y) ((M.R i).v x.g)) ≫ₐ
    (tLUnit _).inv ≫ₐ u.hom ▷ₐ _

private theorem regrade_cradle (Y : Tokens) (x : Atom (M.N i) Grade)
    (e : deg Y = x.g) (u : IsoA one x.aux)
    (g : (M.bench i).Arr one (M.V i Y)) :
    ((Car.mk (A := (M.bench i).A) (R := M.R i)
      (g ≫ₐ (M.bench i).F.map ((tLUnit _).inv ≫ₐ u.hom ▷ₐ _))).regrade e).arr =
    g ≫ₐ (M.bench i).F.map (M.cradle i Y x e u) := by
  obtain ⟨_,_⟩ := x
  cases e
  change g ≫ₐ (M.bench i).F.map ((tLUnit (M.V i Y)).inv ≫ₐ u.hom ▷ₐ _) =
    g ≫ₐ (M.bench i).F.map (aid _ ≫ₐ (tLUnit (M.V i Y)).inv ≫ₐ u.hom ▷ₐ _)
  rw [Mor.aid_seq]

def bunk (p : Pkt (M.N i) Grade) (j : p.idx) (Y : Tokens)
    (e : deg Y = (p.term j).g) (u : IsoA one (p.term j).aux) :
    Mor (M.V i Y) (M.wire i p) :=
  M.cradle i _ _ e u ≫ₐ M.into i p j

theorem berth {p : Pkt (M.N i) Grade} [Subsingleton p.idx] (j : p.idx) (Y : Tokens)
    (e : deg Y = (p.term j).g) (u : IsoA one (p.term j).aux)
    (g : (M.bench i).Arr one (M.V i Y))
    (m : Mat (M.R i) (M.bench i).A (M.seed i) p)
    (h : m.at () j = (Car.mk
      (g ≫ₐ (M.bench i).F.map ((tLUnit _).inv ≫ₐ u.hom ▷ₐ _))).regrade
        (e.trans (sub_zero _).symm)) :
    M.fire i m =
      (M.bench i).F.map (M.germ i).inv ≫ₐ g ≫ₐ
        (M.bench i).F.map (M.bunk i p j Y e u) := by
  refine ((M.bench i).F.iso (M.germ i)).hom_isIso.cancel_left.mp ?_
  change (M.bench i).F.map _ ≫ₐ _ = (M.bench i).F.map _ ≫ₐ _
  rw [← Mor.seq_assoc, ← (M.bench i).F.map_seq,IsoA.hom_inv,
    (M.bench i).F.map_aid,Mor.aid_seq]
  refine ((M.bench i).F.mapBipro (M.wireBipro i p)).ext_in fun k => ?_
  obtain rfl : j = k := Subsingleton.elim ..
  change ((M.bench i).F.map (M.cap i one) ≫ₐ _) ≫ₐ (M.bench i).F.map (M.off i p j) =
    _ ≫ₐ (M.bench i).F.map (M.off i p j)
  rw [Mor.seq_assoc,M.cap_fire_off,h, Car.regrade_regrade,
    Mor.seq_assoc, ← (M.bench i).F.map_seq,bunk,Mor.seq_assoc,M.into_off,Mor.seq_aid]
  exact M.regrade_cradle i Y (p.term j) e u g

end aux
end Machine

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
