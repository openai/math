module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Socket

/-!
# Curve-level interpretations of the inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

open Canvas Songbook
variable {k l : Type} [Field k] [Field l] {D : Clock k} {e : Retag k l}
variable {C : Canvas l} {r : Link e D (complete C.span)}
variable (R : Reception r) (L : C.Card)
variable {T : Type} {I J : Cof}

abbrev cable (I) : Hue (stage C.span I) (C.Band (right I)) :=
  (Card.onTime L).T (stageId I)

theorem cable_sound (h : L.label.Universal) (I) : (cable L I).Sound where
  snd := L.label.flowLabel_snd _ L.stable
  cold := by
    have t : (cable L I).cold = L.label.T (stageId I) :=
      TransLaw.ext fun f x => congrArg Prod.fst (L.label.flowLabel_incl _ L.stable f x)
    rw [t]; exact h _

/-- Label available even on the presentation of the intrinsic recipe. -/
abbrev jacket (I) : Hue (D.clear I) (C.Band (right I)) :=
  (cable L I).view (R.tv I)

theorem jacket_sound (h : L.label.Universal) (I) (v : R.Heard I) : (jacket R L I).Sound :=
  Hue.Sound.view _ (cable_sound L h I) (R.seat I).leg (v I Set.Subset.rfl).1

variable {K : OpenSubgroup C.K} (a : C.Here K (stageId I)) {P : Port D I T}

/-- The cover identification at I. -/
abbrev Plug (P : Port D I T) :=
  Knot ((lensLeaf L a).view (R.tv I)) P

abbrev nextA (d : Earlier J I) : C.Here K (stageId J) :=
  C.has_mono K (post d).base.ok a

/-- `bookcase` is a sheet iso. -/
def connector (d : Earlier J I) :
    Knot (lensLeaf L (nextA a d)) ((lensLeaf L a).view (dropTo C.span d).below) :=
  ⟨bookcase L (post d) (nextA a d) a, fun X x =>
    (((Card.onTime L).sheet (post d) (lensSheets a)).val X x).toPerm.bijective⟩

abbrev nextP (d : Earlier J I) (u : Plug R L a P) :
    Plug R L (nextA a d) (shift d P) :=
  R.socket d (connector L a d) u
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
variable (u : Plug R L a P)

/-- Model-coefficient match as linearized field bundle, over `u`. -/
def Matches (V : TimedVerse a i) (B : SheetBundle P j) :=
  Aligned u (transport (R.tv I) (radioPanel L V)) B

variable {R L a u}
variable {V : TimedVerse a i} {B : SheetBundle P j}

abbrev soon (V : TimedVerse a i) (d : Earlier J I) : TimedVerse (nextA a d) i :=
  earlier V (post d).base.ok (nextA a d)

theorem Matches.postpone (d : Earlier J I) (h : Matches R L a u V B) :
    Matches R L _ (nextP R L a d u) (soon V d) (transport (D.step d).below B) :=
  R.socket_bundle d (Alike.of_gauge (firstPanel L (a := nextA a d) (post d) V)) h
theorem Matches.twist (h : Matches R L a u V B)
    {W : TimedVerse a Unit} {A : Tint P}
    (g : Aligned u (W.bundle (jacket R L I)) A.line) :
    Matches R L a u (twisted V W) (lamp B A.line) :=
  Aligned.lit h g

open Forms Monitor
variable [Points k] [Points l] [HaveOmega k]
variable [Fintype (Leaves K)] [DecidableEq (Leaves K)]
  [Fintype T] [DecidableEq T]

theorem Matches.listen (h : Matches R L a u V B)
    (z : R.Heard I) (pick : PickUp e)
    {U : C.Scorebook} (g : Rightful C.span U) :
    listen B (Strong U L V) (measurement U L V) :=
  R.wired z pick ((g.principal I I.enumerate).exact _) h (sample_native U L g I _ V)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
