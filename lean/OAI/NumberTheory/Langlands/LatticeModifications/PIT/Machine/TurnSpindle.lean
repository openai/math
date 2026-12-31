module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.PackWire
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.RibReel

/-! # Rewinding followed by an arbitrary reindex -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}


namespace Machine

variable (M) (i : I)

theorem turn_spindle (a : M.N i) (x y z : Atom (M.N i) Grade)
    (h : x.g = y.g) (k : y.g = z.g)
    (c : IsoA (x.aux ⊗ₒ a) y.aux) (d : IsoA y.aux z.aux) :
    M.turn i a x y h c ≫ₐ (M.spindle i y z k d).hom =
      M.turn i a x z (h.trans k) (c.trans d) := by
  rcases x with ⟨g,_⟩
  rcases y with ⟨j,_⟩
  rcases z with ⟨l,_⟩
  change g = j at h
  change j = l at k
  subst j l
  simp [turn, spindle, wr_seq, IsoA.tensor]

variable {p q r : Pkt (M.N i) Grade} (a : M.N i)

theorem rewinds_of_reel {k : Mor (M.wire i p ⊗ₒ a) (M.wire i q)}
    (d : PktPerm q r)
    (h : M.Rewinds i p r a (k ≫ₐ (M.reel i d).hom)) :
    M.Rewinds i p q a k := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.trans d.reindex.symm, fun j => ?_⟩
  let n := (e.trans d.reindex.symm) j
  have hn : d.reindex.symm (e j) = n := rfl
  specialize h j
  rw [show e j = d.reindex n by rw [← hn, d.reindex.apply_symm_apply]] at h
  obtain ⟨g, c, h⟩ := h
  refine ⟨g.trans (d.degree n).symm, c.trans (d.iso n).symm, ?_⟩
  apply (M.reel i d).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, h, Mor.seq_assoc, into_reel,
    ← Mor.seq_assoc (M.turn i _ _ _ _ _) (M.spindle i _ _ _ _).hom,
    turn_spindle]
  suffices (c.trans (d.iso n).symm).trans (d.iso n) = c by rw [this]
  apply IsoA.ext; simp

end Machine

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

