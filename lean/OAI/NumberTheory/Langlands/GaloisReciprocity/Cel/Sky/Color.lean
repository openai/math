module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Geometry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Contact

/-! Contact witness on C on continuous tests. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {l : Label K C} {e A : Amp} {I : Finset ℤ}

abbrev Page (C : Type) [TopologicalSpace C] (A : Amp) :=
  ContinuousMap (TimeGroup C) (Level A)

def play (I : Finset ℤ) (f g : Page C A) (t : Tape e C) : ℝ :=
  clash (fun i j : I => contact e i.val j.val t.1.val)
    (fun i => f (lane i.val t)) (fun i => g (lane i.val t))

@[fun_prop] lemma continuous_play (f g : Page C A) :
    Continuous (play (e := e) I f g) := by
  unfold play clash dif
  fun_prop

def Label.stamp (l : Label K C) (x : TimeGroup K) : TimeGroup C :=
  (x.1, l.mark x.2)

@[fun_prop] lemma Label.stamp_cont : Continuous l.stamp := by unfold Label.stamp; fun_prop

/-- Continuous page profile clipped to the legs. -/
def clip (l : Label K C) (e : Amp) (I : Finset ℤ) (f : Page C A) : Profile K where
  toFun := fun z => ((f (l.stamp z)).val / A.val) * roof K e A I z
  isSignal := (roof K e A I).isSignal.continuous_mul (by fun_prop)
  nonneg z := mul_nonneg (div_nonneg (f _).property.1 A.pos.le) ((roof K e A I).nonneg _)

lemma clip_apply (f : Page C A) (z) :
    clip l e I f z = if z.1.toAdd ∈ box e I then (f (l.stamp z)).val else 0 := by
  simp only [clip, roof_apply]
  split
  · exact div_mul_cancel₀ _ A.pos.ne'
  · exact mul_zero _

lemma clip_fits (f : Page C A) : Fits e A I (clip l e I f) := by
  rw [fits_iff]
  intro z
  rw [clip_apply, roof_apply]
  split
  · exact (f _).property.2
  · exact le_rfl

/-- Colored contact witness. -/
structure Color (L : Lens l e A I) (m : ProbabilityMeasure (Tape e C)) : Prop where
  marginal : ∀ i ∈ I, m.toMeasure.map (lane i) = (laneLaw K e i).map l.stamp
  links : ∀ i ∈ I, ∀ j : ℕ+, i+j ∈ I →
    ∀ᵐ t ∂m.toMeasure, (t.2 i, t.2 (i+j)) ∈ L.J.edge j
  price : ∀ H, L.long ≤ H → ∀ f g : Page C A,
    L.fee H (clip l e I f) (clip l e I g) = e.val * ∫ t, play I f g t ∂m.toMeasure

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
