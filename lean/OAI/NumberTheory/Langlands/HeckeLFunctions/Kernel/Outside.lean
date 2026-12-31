module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.PlaceDegree
public import OAI.NumberTheory.Langlands.FundamentalCurve.FiniteReg
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.PointRestrict

/-!
# The outside part of a finite-place contribution

Paper 3 §27. The time-zero slice outside the field subgroup contributes
exactly the different term via the regularized subtraction.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.NumberField _root_.MeasureTheory CompactlySupported TimeGroup FundamentalCurve HilbRep

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K] [FiniteOutside K]
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (E : HilbRep (ZF K ι)) [FiniteDimensional ℂ E] (h : TimeTest)

/-- Formula on the entire regularized slice over `v`, and contribution from
outside the field subgroup on that slice. -/
theorem outside (v : FinPlace F) (x : PlacePt K) (hx : x.place ι = v.toPlace) :
    let b := sliced (profile E h) (tr E)
    let u := fun z => b z - if z.1.toAdd = 0 then b 1 else 0
    let S := Set.range (incl (KF K ι))
    let n : ℂ := absDegree v.Comp
    Integrable u x.contact ∧
    contribution E h v.toPlace = n * (∫ z, u z ∂x.contact) ∧
    MeasurableSet S ∧
    n * (∫ z in Sᶜ, u z ∂x.contact) =
      -(Module.finrank ℂ E : ℂ) * absDiffExp v.Comp * v.logNorm * h 0 := by
  obtain ⟨P, rfl⟩ := Prolong.exists_pt ι v.toPlace x hx
  intro b u S n
  have hs : MeasurableSet S := (measurableEmbedding_incl _).measurableSet_range
  have fp : P.pt.rational = (v.restrict (algebraMap ℚ F)).toPlace := by
    rw [← P.pt.restrict_rational ι, hx]
    rfl
  obtain ⟨hu, eu⟩ := (ok (profile_slice_cyl E h (tr E)) P.pt).finite fp
  rw [contribution_eq E h _ P.pt hx, eu]
  refine ⟨hu, rfl, hs, ?_⟩
  let A : Set (TimeGroup K) := {z | z.1 = 1 ∧ z.2 ∉ KF K ι}
  have hm := congrArg (fun x : ENNReal => (x.toReal : ℂ)) (FiniteOutside.formula P)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal v.logNorm_pos.le] at hm
  have w : Sᶜ.indicator u = A.indicator (fun _ => -b 1) := by
    ext z
    by_cases hz : z ∈ S
    · have ha : z ∉ A := fun h => h.2 ((mem_range_incl _ _).mp hz)
      simp [hz, ha]
    · have hf : b z = 0 := sliced_trace_out E h z hz
      have ha : z.2 ∉ KF K ι := fun hh => hz ((mem_range_incl _ _).mpr hh)
      have em : z ∈ A ↔ z.1.toAdd = 0 := ⟨And.left, fun h => ⟨h,ha⟩⟩
      by_cases ht : z.1 = 1 <;> simp [Set.indicator, hz, em, u, hf, ht]

  have ha : MeasurableSet A := by
    have : A = {z | z.1 = 1} ∩ Sᶜ := by
      ext
      simp only [A, S, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_compl_iff, mem_range_incl]
    rw [this]
    exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter hs.compl
  have e : b 1 = h 0 * Module.finrank ℂ E := by
    change _ = _ * (E.flowRep.dim : ℂ)
    rw [← map_one (incl (KF K ι))]
    rw [show b _ = _ from sliced_trace_incl E h _]
    simp [pulse]
  have hm' : n * (P.pt.contact.real A : ℂ) =
      (absDiffExp v.Comp : ℂ) * v.logNorm := by
    simpa [n, A, Measure.real] using hm
  rw [← integral_indicator hs.compl, w,
    integral_indicator ha, setIntegral_const, Complex.real_smul,
    ← mul_assoc, hm', e]
  ring

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
