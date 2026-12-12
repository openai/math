module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
public import OAI.NumberTheory.Transcendence.Lefschetz.An

/-! Betti presheaf satisfies MV. -/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

lemma mv_an [BettiExcision] {S : Scheme.{0}} (s : S.pt ℂ) (A : Type) [AddCommGroup A] :
    Deligne.MV (via (SFT.anFunctor s) A) where
  empty {X} h i := by
    have : IsEmpty (X.pt s) := ⟨fun x => h.false (x.val.hom default)⟩
    change Subsingleton ((cochain A (X.pt s)).H i)
    infer_instance
  square {X Y Z W i f g j} e h := BettiExcision.excision s A i f g j e.isExcision h

end OAI.NumberTheory.Transcendence.Betti
