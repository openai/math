module

public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Replica comparison and attainment in the opposite wire system -/

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (S : WireSys C) {X Y Z : C}

private theorem cyl12_op (p : S.pred (X ⊗ₒ Y)) (Z : C) :
    S.toOp _ (S.ten.cyl12 Z p) =
      S.op.ten.cyl12 Z.op (X := X.op) (Y := Y.op) (S.toOp _ p) :=
  congrArg (S.toOp _) (S.map_hom (tAssoc X Y Z) _)

private theorem cyl13_op (p : S.pred (X ⊗ₒ Z)) (Y : C) :
    S.toOp _ (S.ten.cyl13 Y p) =
      S.op.ten.cyl13 Y.op (X := X.op) (Z := Z.op) (S.toOp _ p) := by
  refine (congrArg (S.toOp _) (S.map_hom ((IsoA.refl X).tensor (tBraid Z Y)) _)).trans ?_
  exact congrArg (S.op.map (X.op ◁ₐ (tBraid Z.op Y.op).hom)) (S.cyl12_op p Y)

public theorem replicaDist_opposed (p : S.pred (X ⊗ₒ Y)) (q : S.pred (X ⊗ₒ Z)) :
    S.op.replicaDist (X := X.op) (Y := Y.op) (Z := Z.op)
      (S.toOp _ p) (S.toOp _ q) = S.replicaDist p q :=
  (congrArg₂ dist (S.cyl12_op p Z).symm (S.cyl13_op q Y).symm).trans (S.dist_toOp _ _)

public theorem attained_opposed [S.Attained] : S.op.Attained where
  descend {x y} h p := by
    obtain ⟨q, rfl⟩ := (S.toOp (x.unop ⊗ₒ y.unop)).surjective p
    obtain ⟨u, hu⟩ := S.descend ((S.mass_op y.unop) ▸ h) q
    exact ⟨S.toOp _ u,
      le_of_eq_of_le (congrArg₂ (· * ·)
        (S.dist_toOp (S.ten.cyl y.unop u) q) (S.mass_op y.unop))
        (hu.trans (S.replicaDist_opposed q q).ge)⟩

end OAI.NumberTheory.Langlands.WireSys
