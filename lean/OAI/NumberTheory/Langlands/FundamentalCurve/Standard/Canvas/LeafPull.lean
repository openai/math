module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.LeafForms
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Product

/-!
# Harmonic comparison under pullback on field covers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

namespace Canvas

open Songbook Shape Filter Topology
variable {C : Canvas k} {i j l : Timed}
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]


variable {A A' : OpenSubgroup C.K} {p : C.G.Z → H →L[ℂ] H}

variable [Fintype (Leaves A)] [DecidableEq (Leaves A)]

section Pull

variable [Fintype (Leaves A')] [DecidableEq (Leaves A')]
variable {a' : C.Here A' j} (f : i ⟶ j) (e : A ≤ A') (a : C.Here A i) (V : Verse a' ι)

/-- Pullback of a field-cover coefficient along a span arrow
and to a further field. -/
def versePull : Verse a ι :=
  (V.pull (C.send f.base.ok)).reindex (a.restrict f.base.ok a' e)

omit [Fintype (Leaves A')] [DecidableEq (Leaves A')] [Fintype (Leaves A)]
    [DecidableEq (Leaves A)] [Points k] in
theorem verseRep_pull : verseRep (versePull f e a V) =
    (verseRep V).comp (C.overMap f.base.ok e) := rfl

/-- Pullback on harmonic sections with coefficients: base comparison followed by
copying to sheets. -/
def fieldPlay (U : C.Scorebook) (L : C.Card) :
    FieldSections U L V →ₗ[ℂ] FieldSections U L (versePull f e a V) :=
  (via ((V.pull (C.send f.base.ok)).replicate (a.restrict f.base.ok a' e))).comp
    (reverb U L (ρ := verseFlat V) (σ := (V.pull (C.send f.base.ok)).flat)
      (f := f) (fun _ => rfl))
variable [CompleteSpace H] {U : C.Scorebook} {L : C.Card}

namespace Audition
variable (D : Audition U L p) (b : Phrasing p)

theorem fieldPull (x) :
    (D.fieldForms b (versePull f e a V) (fieldPlay f e a V U L x)).val =
      lines (p (f.tag,1)) (D.fieldForms b V x).val := by
  have e1 : Echoes f (verseFlat V) (V.pull (C.send f.base.ok)).flat := fun _ => rfl
  have e2 := D.via_rule (σ := verseFlat (versePull f e a V))
    ((V.pull (C.send f.base.ok)).replicate (a.restrict f.base.ok a' e)) (reverb U L e1 x)
  rw [D.pull_rule] at e2
  refine (congrArg (leafCol (baseLeaf A)) e2).trans ?_
  rw [copies,leaf_route,mix_one]
  rfl

theorem fieldUntimed (h : f.tag = 1) (x) :
    (D.fieldForms b (versePull f e a V) (fieldPlay f e a V U L x)).val =
      (D.fieldForms b V x).val := by rw [fieldPull,h]; exact PiLp.ext fun _ => b.one _
include D b in
theorem fieldPull_converges (h : f.tag = 1) (x y) :
    Lines.Converges (fun n => fieldPlay f e a V U L (x n)) (fieldPlay f e a V U L y) ↔
      Lines.Converges x y := by
  rw [D.fieldConverges b, D.fieldConverges b]; simp_rw [D.fieldUntimed f e a V b h]

include D b in
theorem fieldPull_bijective {a₂ : C.Here A j} (W : Verse a₂ ι) (h : f.tag = 1) :
    Function.Bijective (fieldPlay f le_rfl a W U L) := by
  have he : FieldTones p (verseRep (versePull f le_rfl a W)) =
      FieldTones p (verseRep W) := by
    rw [verseRep_pull]
    unfold FieldTones
    congr 1
    ext g
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, C.overMap_on]
  constructor
  · intro x y hxy
    apply (D.fieldForms b W).injective
    apply Subtype.ext
    rw [← D.fieldUntimed f le_rfl a W b h x, ← D.fieldUntimed f le_rfl a W b h y,hxy]
  · intro y
    let z := D.fieldForms b (versePull f le_rfl a W) y
    obtain ⟨x,hx⟩ := (D.fieldForms b W).surjective ⟨z.val,he ▸ z.property⟩
    refine ⟨x,(D.fieldForms b _).injective (Subtype.ext ?_)⟩
    rw [D.fieldUntimed f le_rfl a W b h,hx]

end Audition
end Pull
section Time

variable {a : C.Here A i}

abbrev Metered (C : Canvas k) (i : Timed) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  FrameRep (C.Band i.obj × Disc Time) ι

variable (ρ : C.Metered i ι) (t : Time)

abbrev forgetTime : C.Co i ι := ρ.comp (.inl _ _)

def adjust := ρ (1, Disc.of t⁻¹)

omit [Points k] in
theorem adjust_commutes :
    (forgetTime ρ).Intertwines (forgetTime ρ) (adjust ρ t).val :=
  fun g => congrArg Units.val (FrameRep.inl_commutes ρ g (Disc.of t⁻¹)).symm

omit [Points k] in
theorem forget_echoes :
    Echoes (Shape.flow.time i t) (forgetTime ρ) (forgetTime ρ) :=
  echoes_iff.mpr (fun _ => rfl)

def timed (U : C.Scorebook) (L : C.Card) :
    Module.End ℂ (Sections U L (forgetTime ρ)) :=
  (via (adjust_commutes ρ t)).comp (reverb U L (forget_echoes ρ t))

abbrev Card.onTime (L : C.Card) :=
  L.label.flowLabel Shape.flow (Card.stable L)

variable {U : C.Scorebook} {L : C.Card}
/-- Geometrically, pullback uses transport of the linearization along
the tautological time arrow. -/
theorem look_timed (x X) :
    look X (timed ρ t U L x) =
      warp (mapping U (Shape.flow.time i t) X) (dropGL (((Card.onTime L).T i).push ρ |>.trans
        ((C.span.deck (Shape.flow.time i)).shift t X))) (look ((C.span.map (Shape.flow.time i t)).obj X) x) := by
  let mk := (mapping U (Shape.flow.time i t) X)
  let d := (node U i).dec X
  let s := C.span.shift (Shape.flow.time i t) X
  refine warp.comp mk d.hom_id mk (a := labMat L.label (forgetTime ρ) s)
    (b := ContinuousMap.const _ (adjust ρ t).val)
    (c := dropGL (((Card.onTime L).T i).push ρ |>.trans
        ((C.span.deck (Shape.flow.time i)).shift t X)))
    rfl (fun p => ?_) (look ((C.span.map (Shape.flow.time i t)).obj X) x)
  rw [lab_apply,op_id,spaceMap_id,ContinuousMap.id_apply,L.label.lab_shift]
  change (ρ (1,Disc.of t⁻¹)).val * (ρ (((L.label.gauge (Shape.flow.time i t)).val X p)⁻¹,1)).val =
    (ρ (((L.label.flowLabel Shape.flow (Card.stable L)).T i).trans ((C.span.deck (Shape.flow.time i)).shift t X) p)).val
  rw [← Units.val_mul,← map_mul, Pseudo.Label.flowLabel_shift]
  simp
theorem Audition.time_formula (D : Audition U L p) (x) :
    (D.forms (forgetTime ρ) (timed ρ t U L x)).val =
      mix (adjust ρ t).val (lines (p (t,1)) (D.forms _ x).val) := by
  rw [timed,LinearMap.comp_apply,D.via_rule,D.pull_rule]
  rfl

abbrev TimedVerse (a : C.Here A i) :=
  SheetRep (a.sheets.withTime (Disc Time))

variable (V : TimedVerse a ι)

abbrev runField (U : C.Scorebook) (L : C.Card) (V : TimedVerse a ι) (t : Time) :
    Module.End ℂ (FieldSections U L V.noTime) :=
  timed (i := i) V.flat t U L

def beat (V : TimedVerse a ι) : Disc Time →ₜ* FrameGL ι :=
  (V.fiber (a.isStab.withTime _)).comp (.inr _ _)
/-- Time on field cover; coefficient action inverse. -/
theorem Audition.timeField [CompleteSpace H] (D : Audition U L p) (b : Phrasing p) x :
    (D.fieldForms b V.noTime (runField U L V t x)).val =
      mix (beat V (Disc.of t⁻¹)).val (lines (p (t,1)) (D.fieldForms b V.noTime x).val) := by
  refine (congrArg (leafCol (baseLeaf A)) (D.time_formula (i := i) V.flat t x)).trans ?_
  let g : C.Band i.obj × Disc Time := (1,Disc.of t⁻¹)
  let y := lines (p (t,1)) (D.forms (verseFlat V.noTime) x).val
  have h : leafCol (a.sheets g.1 (baseLeaf A)) (mix (V.flat g).val y) =
      mix (V.mat g (baseLeaf A)).val (leafCol (baseLeaf A) y) :=
    PiLp.ext fun _ => V.flat_eval _ _ _ _
  rw [show g.1 = 1 from rfl, map_one] at h
  exact h

end Time
end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
