module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.FilmFilm
public import OAI.NumberTheory.Langlands.ED.AnomalyDefs

/-!
# Printer side of the jet test
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open CategoryTheory.Langlands

open scoped Ac
open ED ArithmeticIntersections Arith
variable [Division] {C : Ac.{0}} [Tensor C] {U : Scope C}
    {R R' : Arith} {P : U.Paint R} {s : Scalar R} {s' : Scalar R'}
    {d e : Type} [Fintype d] [Fintype e]
    {T : Target C} {L : TFun R.B R'.B}

def portrait (s' : Scalar R') (L : TFun R.B R'.B) : Iris R :=
  fun A => ⟨gram (A.post L.toAF), s'.homega (A.post L.toAF)⟩

abbrev negStock (P : U.Paint R) (L : TFun R.B R'.B) := P.F.seq L

def Silver (A : Diagram d R.B) (D : Set (Width d)) : Prop :=
  ∀ W, W ∈ D → R.capacity 0 (R.obj (A W)) = bdeg (A W)

/-- Wire-target, active-tape, and ambient-tape pencil compatibilities. -/
structure Cabinet (P : U.Paint R) (s : Scalar R) (s' : Scalar R')
    (T : Target C) (L : TFun R.B R'.B) : Prop where
  valid : s.Valid
  valid' : s'.Valid
  rank (A) : brank (L A) = brank A
  degree (A) : bdeg (L A) = bdeg A
  effective : T.Effective
  tensor : T.PreservesTensor
  seat : T.Preserves s.target P.F.toAF
  aim : s.target.Preserves s'.target L.toAF
  full {d : Type} [Fintype d] {D} {A : Diagram d R'.B} :
    s'.Vertical D A →
    ∃ V, IsPencil T D V ∧ (V.post (negStock P L).toAF).IsoOn A D
  wire (X) : (P.bundle X).Neutral
  wire' (X) : Bundle.Neutral (negStock P L X)

/-- Printer respects pencils on the positive-slope zone;
projection formula for tensoring with neutrals. -/
structure Printer (P : U.Paint R) (s : Scalar R) (T : Target C)
    (F : AF R.B C) : Prop where
  mass (A) : U.sys.mass (F A) = R.capacity 0 (R.obj A)
  pencil {d : Type} [Fintype d] {D} {A : Diagram d R.B} :
    Silver A D → IsPencil s.target D A → IsPencil T D (A.post F)
  projection : Nonempty (BiAI
    (((tensorBi R.B).pre P.F.toAF (.id _)).post F)
    ((tensorBi C).pre (.id _) F))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
