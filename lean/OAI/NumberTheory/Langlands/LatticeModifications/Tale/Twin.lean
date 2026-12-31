module
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.Mor.Regular
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-! # Observation calculus -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open scoped Ac

variable {A C D E : Ac} [Tensor A]
  {s : ActionA C A} {r : ActionA D A} {t : ActionA E A}
  {F : AF C E} {G : AF D E}
  (m : s.ModData t F) (z : r.ModData t G)
  {x y w : C} {p q v : D}

def twin (i : Mor (F x) (G p)) (a) : Mor (F (s x a)) (G (r p a)) :=
  (m.move x a).inv ≫ₐ t.map i (aid a) ≫ₐ (z.move p a).hom

def Tie (i : Mor (F x) (G p)) (j : Mor (F y) (G q))
    (f : Mor x y) (g : Mor (G p) (G q)) : Prop :=
  F.map f ≫ₐ j = i ≫ₐ g

namespace Tie

lemma id (i : Mor (F x) (G p)) :
    Tie i i (aid x) (G.map (aid p)) := by simp [Tie]

lemma seq {i : Mor (F x) (G p)} {j : Mor (F y) (G q)} {k : Mor (F w) (G v)}
    {f g h l} (u : Tie i j f g) (u' : Tie j k h l) :
    Tie i k (f ≫ₐ h) (g ≫ₐ l) := by
  unfold Tie at *
  rw [AF.map_seq,Mor.seq_assoc,u', ← Mor.seq_assoc,u,Mor.seq_assoc]

lemma map {i : Mor (F x) (G p)} {j : Mor (F y) (G q)} {f g}
    (u : Tie i j f (G.map g)) {a b} (h : Mor a b) :
    Tie (twin m z i a) (twin m z j b)
      (s.map f h) (G.map (r.map g h)) := by
  apply (m.move x a).hom_isIso.cancel_left.mp
  unfold Tie at u
  dsimp only [twin]
  rw [← raₐ% m.natural,raₐ% IsoA.hom_inv,Mor.seq_assoc,raₐ% IsoA.hom_inv,
    Mor.seq_assoc,← z.natural, ← raₐ% t.map_seq,← raₐ% t.map_seq,u]
  simp

lemma last (i : Mor (F x) (G p)) :
    Tie (twin m z i (tUnit A)) i (s.unit _).hom (G.map (r.unit _).hom) := by
  apply (m.move x _).hom_isIso.cancel_left.mp
  dsimp only [twin]
  rw [raₐ% m.unit,Mor.seq_assoc,raₐ% IsoA.hom_inv,Mor.seq_assoc,z.unit,t.unit_nat]

private lemma unfoldTwin (i : Mor (F x) (G p)) (a b) :
    t.map (m.move x a).hom (aid b) ≫ₐ
      (m.move _ _).hom ≫ₐ twin m z (twin m z i a) b =
    t.map (t.map i (aid a)) (aid b) ≫ₐ
      t.map (z.move _ _).hom (aid b) ≫ₐ (z.move _ _).hom := by
  dsimp only [twin]
  rw [raₐ% IsoA.hom_inv, ← raₐ% t.map_seq, ← raₐ% t.map_seq,
    raₐ% IsoA.hom_inv]

lemma join (i : Mor (F x) (G p)) (a b) :
    Tie (twin m z (twin m z i a) b) (twin m z i (a ⊗ₒ b))
      (s.assoc ..).hom (G.map (r.assoc ..).hom) := by
  have e : (t.map (m.move x a).hom (aid b)).IsIso :=
    (t.right b).map_isIso (m.move x a).hom_isIso
  apply (m.move (s x a) b).hom_isIso.cancel_left.mp
  apply e.cancel_left.mp
  rw [raₐ% unfoldTwin,z.assoc,raₐ% t.assoc_nat,tMap_aid,
    raₐ% m.assoc,twin,raₐ% IsoA.hom_inv]

lemma test {i : Mor (F x) (G p)} {j : Mor (F y) (G q)} {f h g l}
    (u : Tie i j f g) (u' : Tie i j h l)
    (s : j.SplitMono) (a : g = l) : F.map f = F.map h := by
  obtain ⟨k,e⟩ := s
  subst l
  unfold Tie at *
  simpa [e] using congrArg (· ≫ₐ k) (u.trans u'.symm)

end Tie
end OAI.NumberTheory.Langlands.LatticeModifications.Tale
