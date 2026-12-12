module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Record

/-! # Recording log classes through base change -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence

variable {J : Type} [SmallCategory J]

namespace Cell
open Cx

variable {S T : Scheme.{0}} (A : Cell J)
    (F : J ⥤ SFT T) (u : S ⟶ T)

def mapBase :
    Along (A.map (F ⋙ SFT.baseChangeFunctor u)) (A.map F) u :=
  A.mapAlong (𝟙 _)

lemma isCart_mapBase : (A.mapBase F u).IsCart :=
  A.isCart_mapAlong (𝟙 _)

variable {F u}

lemma mapBase_square {P : (SFT S)ᵒᵖ ⥤ Cx} {Q : (SFT T)ᵒᵖ ⥤ Cx}
    {C : Jᵒᵖ ⥤ Cx} {D : Jᵒᵖ ⥤ Cx}
    (f : NatX C (F.op ⋙ Q))
    (g : NatX D ((F ⋙ SFT.baseChangeFunctor u).op ⋙ P))
    (a : NatX C D) (b : NatX Q ((SFT.baseChangeFunctor u).op ⋙ P))
    (h : ∀ j, (b.app (op (F.obj j))).comp (f.app (op j)) =
      (g.app (op j)).comp (a.app (op j))) :
    ((A.mapBase F u).pull b).comp (A.cohAlong F f) =
      (A.cohAlong (F ⋙ SFT.baseChangeFunctor u) g).comp (A.cohNat a) := by
  ext n x i q
  simpa [mapBase, Along.val_pull_mapAlong] using!
    congrArg (fun t => Cx.Hom.f t q (x.val i q)) (h (A.X i))

end Cell

open Geo LogFam DiffSpace

attribute [local irreducible]
  TraySh.U TraySh.U.map CxSh.sectionCx CxSh.god
  CxSh.Arrow.rg CxSh.Hom.rg

variable {K L : Type} [Field K] [Field L]

section
attribute [local irreducible] derived

private lemma two {A : Cx} {B : Cx} {C : Cx} {D : Cx} {E : Cx} {F : Cx}
    {x : A ⟶ₖ B} {y : B ⟶ₖ C} {x' : D ⟶ₖ E} {y' : E ⟶ₖ F}
    {a : A ⟶ₖ D} (b : B ⟶ₖ E) {c : C ⟶ₖ F}
    (h : b.comp x = x'.comp a) (k : c.comp y = y'.comp b) :
    c.comp (y.comp x) = (y'.comp x').comp a := by
  rw [← Cx.Hom.comp_assoc, k, Cx.Hom.comp_assoc, h, Cx.Hom.comp_assoc]

lemma Geo.LogToD_base (u : K →+* L) (X : SNC K) :
    ((dRbase u).app (op X.U)).comp ((LogToD K).app (op X)) =
      ((LogToD L).app (op (X.baseChange (Sp.map u)))).comp
        ((logsBase derived u).app (op X)) :=
  two ((Nbase u).app (op X.U)) (logsOpen_base derived u X)
    (congrArg (fun a => Cx.NatX.app a (op X.U)) (dRunit_base u))

end

namespace IntegralSearch.LogRecord

variable (X : J ⥤ SNC K) (A : Cell J) (i : ℤ)

attribute [local irreducible] derived

abbrev logs := X ⋙ SnPair.log _
abbrev opn := X ⋙ SnPair.openF _

def enter : Cx.NatX (DR (logs X)) ((opn X).op ⋙ dR K) :=
  (LogToD K).whisker X.op

def record : (A.coh (DR (logs X))).H i →+ (A.map (opn X)).HD i :=
  (A.cohAlong _ (enter X)).H i

variable (u : K →+* L)

abbrev extend := X ⋙ SnPair.baseChangeFunctor (Sp.map u)

abbrev bc : DMap (logs (extend X u)) (logs X) (LogSch.unitsMap (Sp.map u)) :=
  (SnPair.logBase (Sp.map u)).whisker X

lemma pull_record (x) :
    (A.mapBase (opn X) (Sp.map u)).pullD i (record X A i x) =
      record (extend X u) A i ((A.cohNat (bc X u).dr).H i x) :=
  Cx.square_H_apply
    (A.mapBase_square (enter X) (enter (extend X u)) (bc X u).dr (dRbase u)
      (fun j => LogToD_base u (X.obj j))) x

end IntegralSearch.LogRecord

namespace IntegralSearch.Frame

attribute [local irreducible] derived derivedF incF

variable (F : Frame J) (p : ℕ) (h : F.projective) (A : Cell J) (i : ℤ)

lemma record_log (x) :
    F.record p A i x =
      LogRecord.record (F.pair h) A i ((A.cohNat (drInc F.lb p)).H i x) := by
  erw [record, LogRecord.record, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    Cell.cohAlong_pre]
  rfl

end IntegralSearch.Frame

end OAI.NumberTheory.Transcendence
