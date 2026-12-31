module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Sees

/-! # Tagged readings -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {C D E E' : Ac.{0}} {x : C} {y : D} {a b : E}

/-- Two viewer readings agree, each with the given tag on an object. -/
def Tagged (x : C) (V : AF C E) (p : IsoA (V x) a) (W : AF C E) (q : IsoA (W x) a) :=
  ∃ i : AI V W, (i.app x).hom ≫ₐ q.hom = p.hom

namespace Tagged
variable {V W P : AF C E} {p : IsoA (V x) a} {q : IsoA (W x) a} {r : IsoA (P x) a}

lemma trans (h : Tagged x V p W q) (k : Tagged x W q P r) : Tagged x V p P r := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,k⟩ := k
  refine ⟨i.trans j,?_⟩
  change ((i.app x).hom ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc,k,h]

lemma symm (h : Tagged x V p W q) : Tagged x W q V p := by
  obtain ⟨i,h⟩ := h
  exact ⟨i.symm,((i.app x).hom_seq_eq_iff.mp h).symm⟩

lemma post (F : AF E E') (h : Tagged x V p W q) :
    Tagged x (V.seq F) (F.iso p) (W.seq F) (F.iso q) := by
  obtain ⟨i,h⟩ := h
  exact ⟨i.post F,(F.map_seq ..).symm.trans (congrArg F.map h)⟩

lemma adjust (α : IsoA a b) (h : Tagged x V p W q) :
    Tagged x V (p.trans α) W (q.trans α) := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,by rw [IsoA.trans_hom,IsoA.trans_hom, ← Mor.seq_assoc,h]⟩

end Tagged

lemma Spots.tag {V V' : AF C E} {W W' : AF D E} {m : Matinee x y} {d : IsoA a b}
    {p : IsoA (V x) a} {q : IsoA (W y) b} {p' : IsoA (V' x) a} {q' : IsoA (W' y) b}
    (l : Tagged x V' p' V p) (r : Tagged y W' q' W q)
    (h : Spots m V W p q d) : Spots m V' W' p' q' d := by
  obtain ⟨i,l⟩ := l
  obtain ⟨j,r⟩ := r.symm
  obtain ⟨k,h⟩ := h
  refine ⟨i.trans (k.trans (j.pre _)),?_⟩
  change ((i.app x).hom ≫ₐ (k.app x).hom ≫ₐ (j.app _).hom) ≫ₐ _ = _
  rw [Mor.seq_assoc,Mor.seq_assoc,← j.natural, ← Mor.seq_assoc (k.app x).hom,h]
  simp only [IsoA.trans_hom,IsoA.symm_hom,Mor.seq_assoc,← l]
  have e : q.inv ≫ₐ (j.app y).hom = q'.inv := by
    apply q'.hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,r,q.inv_hom,q'.inv_hom]
  rw [e]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
