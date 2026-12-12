module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveOne
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch

/-! # Quotients of Jacobians over Qbar -/

public section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell

/-- Any quotient (in Hodge comparison systems) of the H₁ of a pointed
compact curve is realized by a pointed map to an abelian variety. -/
class JacCompact : Prop where
  exists_quotient {X : SchFT qbar} (h : IsCompactCurve X)
    (x : SFT.base (Sp qbar) ⟶ X)
    {n : Type} [DecidableEq n] [Fintype n] (r : (single X).Frames qbarMap 1 n)
    {U : Submodule ℂ (n → ℂ)} (hu : r.hsys.dual.IsSub U) :
    ∃ (A : AGp (Sp qbar)) (f : X ⟶ A.alg), A.AbVar ∧ x ≫ f = A.zeroHom ∧
      Function.Injective (pullB qfiber ℚ 1 (singleMap f)) ∧
      ∀ {m : Type} [DecidableEq m] [Fintype m] (b : (single A.alg).BBasis qbarMap 1 m),
        (pullMat qbarMap (singleMap f) b r.b)ᵀ.mulVecLin.ker = U

end OAI.NumberTheory.Transcendence.MixedTate
