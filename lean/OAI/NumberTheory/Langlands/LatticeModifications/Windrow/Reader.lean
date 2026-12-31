module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Dross
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Reading swaps back through a joint observation -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open scoped Ac

variable {A C D E : Ac.{0}} [Tensor A]
    (s : ActionA C A) (t : ActionA D A) (u : ActionA E A)
    (F : AF C D)

structure Reader where
  i : AF D E
  n : t.ModData u i
  m : s.ModData u (F.seq i)

namespace Reader

variable {s t u F} (r : Reader s t u F)
    {x y : C} {a b : A}

def Fits (p : IsoA (t (F x) a) (F (s x a))) : Prop :=
  (r.n.move _ _).hom ≫ₐ r.i.map p.hom = (r.m.move x a).hom

variable {p : IsoA (t (F x) a) (F (s x a))} {q : IsoA (t (F y) b) (F (s y b))}

lemma natural (h : r.Fits p) (k : r.Fits q) (f : Mor x y) (g : Mor a b) :
    r.i.map (t.map (F.map f) g ≫ₐ q.hom) =
      r.i.map (p.hom ≫ₐ F.map (s.map f g)) := by
  unfold Fits at *
  apply (r.n.move (F x) a).hom_isIso.cancel_left.mp
  rw [r.i.map_seq,r.i.map_seq,← Mor.seq_assoc _ (r.i.map p.hom),h,← raₐ% r.n.natural,k]
  exact r.m.natural f g

variable (w : Dross s t F)

lemma unit (h : r.Fits (w.app x (tUnit A))) :
    r.i.map ((w.app x _).hom ≫ₐ F.map (s.unit x).hom) =
      r.i.map (t.unit _).hom := by
  apply (r.n.move _ _).hom_isIso.cancel_left.mp
  rw [r.i.map_seq,← Mor.seq_assoc,h,r.n.unit]
  exact r.m.unit x

lemma assoc (h : ∀ z, r.Fits (w.app x z)) (k : r.Fits (w.app (s x a) b)) :
    r.i.map (t.map (w.app x a).hom (aid b) ≫ₐ (w.app _ _).hom ≫ₐ F.map (s.assoc x a b).hom) =
      r.i.map ((t.assoc _ _ _).hom ≫ₐ (w.app _ _).hom) := by
  have v : (u.map (r.n.move (F x) a).hom (aid b)).IsIso :=
    (u.right b).map_isIso (r.n.move _ _).hom_isIso
  apply (r.n.move _ _).hom_isIso.cancel_left.mp
  apply v.cancel_left.mp
  rw [r.i.map_seq,r.i.map_seq,r.i.map_seq,raₐ% r.n.assoc,
    ← raₐ% r.n.natural, ← raₐ% u.map_seq,h,Mor.aid_seq,
    ← Mor.seq_assoc _ (r.i.map (w.app _ _).hom),k,h]
  exact r.m.assoc x a b

lemma like (h : r.Fits (w.app x a)) (j : IsoA x y) : r.Fits (w.app y a) := by
  have v : (u.map ((F.seq r.i).map j.hom) (aid a)).IsIso :=
    (u.right a).map_isIso ((F.seq r.i).map_isIso j.hom_isIso)
  unfold Fits
  apply v.cancel_left.mp
  rw [r.m.natural,AF.seq_map,raₐ% r.n.natural,
    ← r.i.map_seq,w.nat,r.i.map_seq,← Mor.seq_assoc,h]
  rfl

end Reader
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
