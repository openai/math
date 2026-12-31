module

public import OAI.NumberTheory.Langlands.PhysSG
public import OAI.NumberTheory.Langlands.RateRefinement

/-!
# Refinement in the syntactic groupoid for physical registers

Paper 1 (`realization:physical-states`). For any `k`-fold refinement
(`w = k*a`), there's an arrow identifying rate `w` with `k` copies
at rate `a`. This identification is monoidal functorial; iterated
refinement is coherent. See `OAI.NumberTheory.Langlands.RateRefinement`.

We also give its recursive characterization by binary joining. Thus
the axiom of compatibility with binary joining (for a family of
payloads over physical registers at the various rates) gives precisely
that under the refinement identification, the payload at rate `w`
matches the product of copies at rate `a`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.PhysSG

open Lab
open scoped SG

variable {k m : ℕ} {a b w : PosReal} {A B : Lab finiteKit}

/-- Refinement. -/
def unpack (h : RateCopies k a w) (A) :
    GA (slot w A) (slot a (slotCopies k A)) :=
  fun _ R => R.unpack h A

lemma unpack_gate (h : RateCopies k a w) (e : Gate A B) :
    (slot w).map e ≫₉ unpack h B =
      unpack h A ≫₉ (slot a).map ((slotCopies k).gate e) :=
  ext fun R => R.unpack_gate h e

lemma unpack_mul (h : RateCopies k a w) (A B : Lab finiteKit) :
    (slot w).mul A B ≫₉ unpack h (A.prod B) =
      unpack h A ⊗₉ unpack h B ≫₉
      (slot a).mul _ _ ≫₉
      (slot a).map ((slotCopies k).mul A B) :=
  ext fun R => R.unpack_mul h A B

lemma unpack_unit (h : RateCopies k a w) :
    (slot w).unit ≫₉ unpack h finiteKit.unit =
      (slot a).unit ≫₉ (slot a).map (slotCopies k).unit :=
  ext fun R => R.unpack_unit h

lemma unpack_one (a A) :
    unpack (.refl a) A = (slot a).map (slotCopies.one A) :=
  ext fun R => R.unpack_one a A

lemma unpack_trans (h : RateCopies m a b) (g : RateCopies k b w) (A) :
    unpack g A ≫₉ unpack h (slotCopies k A) =
      unpack (h.trans g) A ≫₉ (slot a).map (slotCopies.nest m k A) :=
  ext fun R => R.unpack_trans h g A

lemma unpack_step (h : RateCopies k a b) (g : a+b=w) (A) :
    unpack (h.step g) A =
      (join g A).inv ≫₉
      GA.id _ ⊗₉ unpack h A ≫₉
      (slot a).mul _ _ ≫₉
      (slot a).map (slotCopies.cons k A) :=
  ext fun R => R.unpack_step h g A

end OAI.NumberTheory.Langlands.PhysSG
