module

public import OAI.NumberTheory.Langlands.LocalWD.Canonical.TheoryClosure
import OAI.NumberTheory.Langlands.LocalWD.Away.Specialization

/-!
# Away-from-p WD dictionary, with morphisms

Consequence of the compatible frames. Like `deligne`, a verification target.
-/

public section

open scoped OAI.ArithmeticGeometry.Langlands.FF.Canonical OAI.NumberTheory.Langlands.Period.Canonical

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

open LieTheory.Langlands

open WeilDegree

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime]

theorem deligneNatural (h : (resChar K).val ≠ p) (a : QpBar p) :
    ∃ E : ∀ X : FRep (QpBar p) (AbsGal K), X.IsContinuous →
        X.localWD ≃ₗ[QpBar p] X,
      (∀ (X : FRep (QpBar p) (AbsGal K)) hX (w : LocalWeil K) (x : X.localWD),
        X.ρ (LocalWeil.toGalois K w) (E X hX x) =
          E X hX (endExp ((Away.parameter (tower K p) w +
            normChar (LocalWeil K) (QpBar p) w * a - a) • X.localWD.N)
            (X.localWD.r.ρ w x))) ∧
      (∀ (X : FRep (QpBar p) (AbsGal K)) hX Y hY (f : X.Hom Y) (x : X.localWD),
        E Y hY (X.localWDMap f x) = f (E X hX x)) := by
  obtain ⟨hc,⟨A⟩⟩ := (deligne K p h).1
  refine ⟨fun X hX => Away.atPoint (A.frame hX) a, fun X hX => Away.formula _ _, ?_⟩
  intro X hX Y hY f x
  have e : X.localWDMap f = _ := A.map_eq hX hY f
  rw [e]
  exact Away.natural ..

end OAI.NumberTheory.Langlands.LocalWD.Canonical
