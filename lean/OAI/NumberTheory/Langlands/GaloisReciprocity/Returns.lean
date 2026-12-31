module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Selection.Projected
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf
public import OAI.NumberTheory.Langlands.Param.FiniteDefs

/-! Recovery by marked inductions. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

/-- The parameter matches at one place. -/
def Descent.MatchAt
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) (v : FinPlace F) : Prop :=
  (P.locFin v).Unramified ∧ P.gFrobRoots v = (X.gFrobRoots v).map ι

/-- Match by pulse equalities. -/
def Descent.ReadAt
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    (X : FRep (QpBar p) (AbsGal F)) (P : Param (ZF K e)) (v : FinPlace F) : Prop :=
  (P.locFin v).Unramified ∧
  ∀ n : ℕ, P.char (gFrob K e v ^ n) = ι (X.char (v.gFrob ^ n))

variable (K)

open Descent

/-- Recover X=Ind(T ⊗ W) from marked inductions Ind(T ⊗ Y).
The hypotheses don't require matching at the test set `s`.
In effect, for those pulses only one marked induction needs to
match. (To see how they transmit, look at the proof!) -/
class Returns [PeriodRings] : Prop where
  launch
      {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {r : ClosureHom ℚ ℚ}
      (a : MotionArc K r e)
      {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
      (pair : ∀ w, Selection.PairLaw K r ι w)
      {X : FRep (QpBar p) (AbsGal ℚ)}
      (hx : X.Simple) (hg : X.Geometric)
      (s : Set (FinPlace ℚ)) (hs : s.Finite)
      {T W : FRep (QpBar p) (AbsGal F)}
      (ht : T.Simple) (htg : T.Geometric) (hw : W.OpenKer)
      (hi : X.Iso ((T.tensor W).galInd a.f))
      (hv : ∀ v ∈ s, v.UnramOf a.f.base ∧
        ∀ u, u.restrict a.f.base = v → T.Good u ∧ W.Good u)
      (marks : ∀ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 → Y.OpenKer →
        let Z := (T.tensor Y).galInd a.f
        let Q := aut K r ι Z
        Z.Simple ∧ Q.Simple ∧ Satake ι Z Q ∧ ∀ v ∉ s, Z.Good v → ReadAt ι Z Q v) :
      let P := aut K r ι X
      P.Simple ∧ Satake ι X P ∧
        ∃ Y : FRep (QpBar p) (AbsGal F), Y.dim = 1 ∧ Y.OpenKer ∧
          let Z := (T.tensor Y).galInd a.f
          (∀ v ∈ s, Z.Good v) ∧
          ∀ v ∈ s, ReadAt ι Z (aut K r ι Z) v → MatchAt ι X P v

end OAI.NumberTheory.Langlands.GaloisReciprocity
