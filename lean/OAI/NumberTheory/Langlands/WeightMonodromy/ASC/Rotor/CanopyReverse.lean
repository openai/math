module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Away
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalWindow

/-! Reversing agreement at windows. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
    (h : r.Reflects v w)
include h

private theorem red (A B : R.Bundle) (f : Mor A.obj B.obj)
    (hf : ∀ a b : ℝ, ((v.reduce a b).map f).IsIso) (a b : ℝ) :
    ((w.reduce a b).map (r.map A B f)).IsIso := by
  rw [← Mor.seq_aid ((w.reduce a b).map _),
    ← (h.reduceIso (neg_add_cancel b) (neg_add_cancel a) A).hom_inv,
    ← Mor.seq_assoc, h.reduceIso_nat]
  exact (((IsoA.hom_isIso _).seq (r.tmap_isIso (hf _ _))).seq (IsoA.inv_isIso _))

theorem Canopy.reverse {A B : R.Bundle} {e : IsoA A.gen B.gen} (hc : Canopy v A B e) :
    SameAt w (r.bundle A) (r.bundle B) (r.g.iso e).symm := by
  obtain ⟨C, f, g, fi, gi, k, hf, hg⟩ := hc
  refine ⟨r.bundle C, r.map A C f, r.map B C g, ?_, ?_, ?_, red h _ _ _ hf, red h _ _ _ hg⟩
  · rw [r.map_map]; exact r.g.map_isIso fi
  · rw [r.map_map]; exact r.g.map_isIso gi
  · rw [r.map_map, r.map_map, ← k]
    change _ ≫ₐ r.g.map e.inv = _
    rw [← r.g.map_seq, ← Mor.seq_assoc, e.inv_hom, Mor.aid_seq]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
