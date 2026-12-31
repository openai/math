module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Wide
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Pan
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Rent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Wing
import OAI.NumberTheory.Langlands.Profile.Weight

/-! From Wide to Mixed. -/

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
  {l : Label K C} {D : Ports C}
  {E : (TimeGroup K → ℝ) → ℝ≥0∞}
  {m : D.Place → ProbabilityMeasure (ℤ → K)}

private lemma cast_aux {a b c d : ℝ≥0∞} {r x : ℝ} (hr : 0 ≤ r)
    (h : a + b + ENNReal.ofReal x ≤ c + d + ENNReal.ofReal r) :
    (a : EReal) + b ≤ c + (d : EReal) + ↑(r-x) := by
  replace h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  simp only [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hr] at h
  have h' := (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_max_left x 0))).trans h
  replace h' := add_le_add h' (le_refl ((-x : ℝ) : EReal))
  rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
    add_assoc _ (r : EReal), ← EReal.coe_add] at h'
  rwa [sub_eq_add_neg]

private lemma test (h : Wide l D E m)
    (W U V : Profile K) (hw : Reads l.mark W) (hu : Reads l.mark U)
    (hv : Reads l.mark V) (disj : ∀ z, U z * V z = 0) :
    (E (W+U+V : Profile K) : EReal) + E W ≤ E (W+U : Profile K) + (E (W+V : Profile K) : EReal) +
      ↑(fore D.omitted (mix D m) U V + fore D.omitted (mix D m) V U) := by
  obtain ⟨S,J,eq⟩ := exists_fare D m U V
  rw [eq]
  apply cast_aux rebate_nonneg
  have hreads (X : Profile K) (hx : Reads l.mark X) : Reads l.mark (W+X : Profile K) :=
    fun t _ _ h => congrArg₂ (· + ·) (hw t _ _ h) (hx t _ _ h)
  have a := h.allows _ _ (hreads U hu) (hreads V hv) S J
  have i : (W+U) ⊓ (W+V) = W := by
    ext z
    rcases mul_eq_zero.mp (disj z) with hz|hz <;> simp [hz]
  have su : (W+U) - (W+V) = U := by
    apply add_right_cancel (b := W)
    have b := Profile.sub_add_inf (W+U) (W+V)
    rw [i] at b
    exact b.trans (add_comm ..)
  have sv : (W+V) - (W+U) = V := by
    apply add_right_cancel (b := W)
    have b := Profile.sub_add_inf (W+V) (W+U)
    rw [inf_comm, i] at b
    exact b.trans (add_comm ..)
  have s := (Profile.sub_add_eq_sup (W+U) (W+V)).symm
  rw [su, ← add_assoc, add_comm U W] at s
  simpa only [Allow, Profile.signal_sup, Profile.signal_inf, Profile.signal_profile,
    sub_profile, su,sv,s,i] using a

lemma Wide.mixed (h : Wide l D E m) : Mixed l.mark E D.omitted (mix D m) where
  left q := (h.marginals q).1
  right q := (h.marginals q).2
  inequality := by
    intro W U V hw rw nw hu ru nu hv rv nv
    exact test h ⟨W,hw,nw⟩ ⟨U,hu,nu⟩ ⟨V,hv,nv⟩ rw ru rv

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
