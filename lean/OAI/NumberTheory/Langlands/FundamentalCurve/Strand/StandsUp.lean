module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Folds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Stands

/-! Lifting a cell stand. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Tower.Level
variable {M : T.Level} [HaveSpectrum] [B.Valid] [T.Valid]

abbrev standsUp (h : L ≤ M) (p : Set L.Pt → B.R.Place) (V : Set M.Pt) :=
  p (restrictPt h '' V)

variable [HaveCompact] [ResolutionAPI false] [BasedUniqueAPI] [Wind L] [Wind M]
    [TowerCompletionAPI] [TraceKit B.R]

lemma Stand.up {p : Set L.Pt → B.R.Place} (k : Stand p) (h : L ≤ M) :
    Stand (standsUp h p) := by
  have r := folds_restrictPt h
  constructor
  · intro y
    rw [standsUp,r.track_image]
    erw [k.compact (restrictCompactPt h y), label_restrictCompactPt]
  · intro V c
    obtain ⟨d,e⟩ := r.cell_post c
    rw [standsUp,k.weight d,← r.preserving.measure_preimage d.measurable.nullMeasurableSet,e]
  intro V c s ε hs he
  obtain ⟨f,m,ph⟩ := k.cheap (r.cell_post c).1 s ε hs he
  obtain ⟨i,a⟩ := (quotientPoints h).exists_inclusion
  have fare := Gauge.unitFare i.toMap
  obtain ⟨g,b⟩ := fare.sends f
  refine ⟨g,by rw [fare.mass b,one_mul]; exact m,?_⟩
  intro z U u hz
  rw [b.rank]
  have d := ph (TimeGroup.map (projOfLE h) z) _ (r.cell_post u).1 (by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,hz hy,r.acts z y⟩)
  exact d.iso (((gust_commutes a h z _).some.symm).trans
    ((realizer M).c.iso ((gust z).c.iso b.iso.some)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
