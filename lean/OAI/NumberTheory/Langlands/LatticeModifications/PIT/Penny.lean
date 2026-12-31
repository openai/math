module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Single-word plate claims

With a penny receipt, these are raw plate marks sent through the auxiliary and into the singleton.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

lemma Plate.signed_penny (P : Plate p) (i : I) (A : Tokens) :
    P.signed i A (Slip.penny M i A) = P.cut i A := by
  rw [Plate.signed, Slip.penny_map]
  dsimp only [Slip.penny]
  rw [Bench.Eye.map_aid]
  exact Mor.aid_push _

def Receipts.word (A : I → Tokens) (E : Battery M) :
    Receipts M (.word A E) := fun i _ => Slip.penny M i (A i)

/-- Atom multiplier written with the word supplied separately. -/
private def bias (M : Machine I) (i : I) (t : Atom (M.N i) Grade) (A : Tokens)
    (e : deg A = t.g) : Mor (M.V i A ⊗ₒ t.aux) (M.base i t) :=
  (tBraid _ _).hom ≫ₐ t.aux ◁ₐ ((congrArg (M.R i).v e).rec (aid _) :
    Mor (M.V i A) ((M.R i).v t.g))

private lemma atom_bias (P : Plate p) (i : I) (t : Atom (M.N i) Grade) (A : Tokens)
    (e : deg A = t.g) (w : word t = A) :
    P.atom i t (Slip.penny M i A) =
      ((p i).eval.map (bias M i t A e)).push
        ((p i).wr (P.cut i A) t.aux) := by
  subst A
  rw [Plate.atom, Plate.signed_penny, Machine.orient, dite_eq_left e]
  rfl

lemma Plate.claim_word (P : Plate p) (A : I → Tokens) (E : Battery M) (i : I) :
    P.claim (.word A E) i =
      ((p i).eval.map
        ((tBraid _ _).hom ≫ₐ M.into i (Batch.word A E i) ())).push
          ((p i).wr (P.cut i (A i)) (E i)) := by
  have : Unique (Batch.word A E i).idx := inferInstanceAs (Unique Unit)
  rw [Plate.claim, Plate.packet, Finset.univ_unique, Finset.sup_singleton]
  let t := ((Batch.word A E) i).term default
  have h := atom_bias P i t (A i) rfl (Batch.word_term ..)
  have e : bias M i t (A i) rfl = (tBraid _ _).hom := by
    change (tBraid (M.V i (A i)) t.aux).hom ≫ₐ
      t.aux ◁ₐ aid (M.V i (A i)) = _
    rw [tMap_aid, Mor.seq_aid]
  rw [e] at h
  unfold Receipts.word
  erw [h, ← Mor.seq_push, ← AF.map_seq]
  rfl

lemma Receipts.valid_word {U : UFrame I} {A : I → Tokens} (E : Battery M)
    (h : ∀ᶠ i in U.f, (A i).Plain) :
    Receipts.Valid U (.word A E) :=
  h.mono fun _ h _ => by
    rw [Batch.word_term]
    exact Slip.penny_valid h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
