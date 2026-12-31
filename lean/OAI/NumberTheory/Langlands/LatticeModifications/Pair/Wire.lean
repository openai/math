module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flywheel
public import OAI.NumberTheory.Langlands.ActionA.Measured
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
## Realization after changing actors

A compatibility for verifying `pairing`:321's wire conventions.
First place a wire `a` from actor `M` by `d` followed by `F`;
compare this to the realization used to define the theta condition,
namely acting on `F(unit)` (via `d`).

`spun` and `spun_nat` give a natural isomorphism.
We check agreement on the spectator comparison:
acting by `b` on that realization vs realizing `a ⊗ b`.
Thus even the inputs to θ can be read in this placement convention.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open ActionA
open scoped Ac

variable {S E M : Ac.{0}} [Tensor S] [Tensor M] {F : AF S E} {y : ActionA E S}

lemma spun_restrict
    (q : (regular S).ModData y F) (d : TFun M S) (a b : M) :
    (y.restrict d).map (spun q (d a)).hom (aid b) ≫ₐ
        ((y.restrict d).assoc (F (tUnit S)) a b).hom
      = (q.move (d a) (d b)).hom ≫ₐ
        F.map (d.mul a b).hom ≫ₐ (spun q (d (a ⊗ₒ b))).hom := by
  dsimp only [ActionA.restrict, BiAF.pre, AF.id, IsoA.trans, IsoA.refl, BiAF.iso]
  rw [d.map_aid, ← Mor.seq_assoc, spun_mul, Mor.seq_assoc, spun_nat]
  rfl

/-- Exact, length-multiplying action after placing spectators. -/
lemma measured_restrict [Abel S] [Measured S] [Abel E] [Measured E] [Abel M] [Measured M]
    (h : y.IsMeasured) {d : TFun M S} (hd : d.Scales 1) :
    (y.restrict d).IsMeasured where
  -- Following Smoke.measured_outside
  left_exact X := hd.exact.seq (h.left_exact X)
  right_exact a := by
    have i : AI ((y.restrict d).right a) (y.right (d a)) :=
      ⟨fun _ => IsoA.refl _, fun {_ _} g => by
        change y.map g (d.map (aid a)) ≫ₐ aid _ = aid _ ≫ₐ y.map g (aid _)
        simp⟩
    exact (h.right_exact _).of_iso i.symm
  len_mul X a := (h.len_mul X (d a)).trans (congrArg _ (hd.len_eq a))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
