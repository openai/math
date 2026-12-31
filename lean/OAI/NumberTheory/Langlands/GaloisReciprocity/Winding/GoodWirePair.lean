module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GoodWire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Restrict

/-!
# Good wires admit a common motion

Both motion conditions can be achieved simultaneously by
sparse deletion on the Artin motion. No regularity required on
the motions witnessing goodness of the wires.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections _root_.MeasureTheory

section

variable {R : Arith} {P : PrimePlaces R} {G : Type} [MeasurableSpace G]
    [TopologicalSpace G] {m : PrimeMotion P G}

private lemma mass_bound (h : m.Valid) (p) : (m.measure p).real Set.univ ≤ 1 := by
  by_cases hp : p ∈ m.retained
  · rw [m.measure_of_mem hp, measureReal_def, m.law_eq_map p (h.measurable p).aemeasurable,
      Measure.map_apply (h.measurable p) MeasurableSet.univ]
    simp
  · rw [m.measure_of_notMem hp]; simp

variable [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma restrict (h : m.Valid) (hh : m.Horizon) {s} (hs : s ⊆ m.retained)
    (hsp : IsSparse sᶜ) :
    (m.withSet s).Valid ∧ (m.withSet s).Horizon := by
  have hv : (m.withSet s).Valid :=
    ⟨h.places.mono hs, hsp, fun hp => h.continuous (hs hp), h.measurable⟩
  refine ⟨hv, HorizonLaw.congr_sparse hh (mass_bound h) (mass_bound hv) hsp ?_⟩
  intro p hp
  have hp' : p ∈ (m.withSet s).retained := not_not.mp hp
  rw [m.measure_of_mem (hs hp'), (m.withSet s).measure_of_mem hp']
  rfl

end

lemma GoodWire.pair {B : Base} {K : GField} {Q Q' : EpochWire B.R K.G}
    {w w' : ℝ} (h : GoodWire B K Q w) (h' : GoodWire B K Q' w')
    (hv : (B.artin K).Valid) (hh : (B.artin K).Horizon) :
    ∃ m : PrimeMotion B.P K.G, m.Valid ∧ m.Horizon ∧
      Q.Good m w ∧ Q'.Good m w' := by
  obtain ⟨m, hm, hs⟩ := h
  obtain ⟨m', hm', hs'⟩ := h'
  let r := (B.artin K).retained
  let s := {p | p ∈ m.retained ∧ m.h p = (B.artin K).h p}
  let s' := {p | p ∈ m'.retained ∧ m'.h p = (B.artin K).h p}
  obtain ⟨h₁,h₂⟩ := restrict hv hh (s := r ∩ (s ∩ s')) Set.inter_subset_left
    (by rw [Set.compl_inter, Set.compl_inter]; exact hv.sparse.union (hs.union hs'))
  exact ⟨_, h₁, h₂,
    hm.restrict (fun _ hp => hp.2.1.1) (fun _ hp => hp.2.1.2.symm),
    hm'.restrict (fun _ hp => hp.2.2.1) (fun _ hp => hp.2.2.2.symm)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
