module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sees

/-! # Peer algebra on readouts -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {C D E : Ac.{0}} {x : C} {y : D}
variable {a b c : E}

/-- Compatibility through any viewer isomorphism. -/
def Wheel (V W : AF C E) (p : IsoA (V x) a) (q : IsoA (W x) b) (d : Mor a b) :=
  ∃ u : AI V W, (u.app x).hom ≫ₐ q.hom = p.hom ≫ₐ d

namespace Wheel
variable {V W T : AF C E}
variable {p : IsoA (V x) a} {q : IsoA (W x) b} {r : IsoA (T x) c}

lemma iso {d} (h : Wheel V W p q d) : d.IsIso := by
  obtain ⟨u,e⟩ := h
  have t := congrArg (p.inv ≫ₐ ·) e
  rw [IsoA.inv_hom_seq] at t
  rw [← t]
  exact p.inv_isIso.seq ((u.app _).hom_isIso.seq q.hom_isIso)

lemma back {d : IsoA a b} (h : Wheel V W p q d.hom) :
    Wheel W V q p d.inv := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.symm,(u.app x).hom_isIso.cancel_left.mp ?_⟩
  change _ ≫ₐ (u.app x).inv ≫ₐ _ = _
  rw [IsoA.hom_inv_seq, ← Mor.seq_assoc,e,Mor.seq_assoc,d.hom_inv,Mor.seq_aid]

lemma seq {d e} (h : Wheel V W p q d) (g : Wheel W T q r e) :
    Wheel V T p r (d ≫ₐ e) := by
  obtain ⟨u,i⟩ := h
  obtain ⟨v,j⟩ := g
  refine ⟨u.trans v,?_⟩
  change ((u.app _).hom ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc,j,← Mor.seq_assoc,i,Mor.seq_assoc]


lemma pre (f : Matinee y x) {d} (h : Wheel V W p q d) :
    Wheel (f.play.seq V) (f.play.seq W) ((V.iso f.atSeat).trans p) ((W.iso f.atSeat).trans q) d := by
  obtain ⟨u,e⟩ := h
  refine ⟨u.pre f.play,?_⟩
  change (u.app _).hom ≫ₐ W.map f.atSeat.hom ≫ₐ _ =
    (V.map f.atSeat.hom ≫ₐ _) ≫ₐ _
  erw [← Mor.seq_assoc, ← u.natural,Mor.seq_assoc,e,Mor.seq_assoc]

end Wheel

namespace Spots
variable {V : AF C E} {W : AF D E}
variable {p : IsoA (V x) a} {q : IsoA (W y) b}
variable {f : Matinee x y} {d : IsoA a b}

lemma iff_wheel :
    Spots f V W p q d ↔ Wheel V (f.play.seq W) p ((W.iso f.atSeat).trans q) d.hom := by
  unfold Spots Matinee.Displays Wheel
  apply exists_congr
  intro i
  rw [←q.hom_isIso.cancel_right]
  simp


end Spots

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
