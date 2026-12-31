module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.PlaceDiag
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Pieces
public import OAI.NumberTheory.Langlands.FlowLine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Places
public import OAI.NumberTheory.Langlands.FieldContact

/-!
# Field unary diagonal degree and local laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

section

variable {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [BaireSpace G] (X : HilbRep G) [FiniteDimensional ℂ X]

theorem coeff_dual_iso : X.dual.flowRep.Iso X.flowRep.dual := by
  let e : (X →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (X →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap
  refine ⟨Representation.Equiv.mk e.symm fun g => LinearMap.ext fun w => ?_⟩
  exact LinearMap.ext fun x => rfl

theorem coeff_dual_dual : X.dual.flowRep.dual.Iso X.flowRep :=
  (coeff_dual_iso X).dual.trans X.flowRep.dual_dual

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [LocalReg K]
open _root_.NumberField HilbRep
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  (E : HilbRep (ZF K ι)) [FiniteDimensional ℂ E] (h : TimeTest)

def contribution (v : Place F) : ℂ :=
  (KF K ι).index * deg K (piece ι (localContribution E h) v)

lemma contribution_sum :
    HasSum (contribution E h) ((KF K ι).index * deg K (localContribution E h)) :=
  (piece_deg_hasSum ι (localContribution E h)).mul_left _

lemma contribution_finite : (Function.support (contribution E h)).Finite := by
  apply (piece_finite ι (localContribution E h)).subset
  intro v hv h
  exact hv (by rw [contribution, h, map_zero, mul_zero])

lemma contribution_eq (v) (x : PlacePt K) (hx : x.place ι = v) :
    contribution E h v = absDegree v.Comp * bar x (sliced (profile E h) (tr E)) := by
  rw [← localContribution_eq]
  exact piece_place _ _ (localContribution_invariant E h) v x hx

variable (hu : E.Unitary)

omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [LocalReg K] in
lemma sliced_trace_incl (z : ZF K ι) :
    sliced (profile E h) (tr E) (incl (KF K ι) z) =
      pulse h z.1.toAdd * E.flowRep.dual.char z := by
  rw [sliced_apply, profile_incl, map_smul, smul_eq_mul, tr_apply, FRep.char_dual]
  rfl

omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [LocalReg K] in
lemma sliced_trace_out (z : TimeGroup K) (hz : z ∉ Set.range (incl (KF K ι))) :
    sliced (profile E h) (tr E) z = 0 := by
  rw [sliced_apply, profile_out, map_zero]
  rwa [mem_range_incl] at hz

lemma contribution_placeTerm (v) (x : PlacePt K) (hx : x.place ι = v) :
    contribution E h v = _root_.OAI.NumberTheory.Langlands.FundamentalCurve.placeTerm (E.parameter hu) h v x := by
  have e : normalize (sliced (profile E h) (tr E)) =
      extend (KF K ι) (fun z => h z.1.toAdd * (E.parameter hu).dual.char z) := by
    funext z
    by_cases hz : z ∈ Set.range (incl (KF K ι))
    · obtain ⟨w,rfl⟩ := hz
      rw [extend_incl, normalize, sliced_trace_incl,
        E.parameter_char_dual, FRep.char_dual, pulse, Complex.real_smul]
      change (Real.exp (w.1.toAdd / 2) : ℂ) * _ = _
      rw [← mul_assoc, mul_comm (h _), ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      rfl
    · rw [normalize, sliced_trace_out _ _ z hz, smul_zero]
      rw [mem_range_incl] at hz
      symm
      exact extend_eq_zero _ _ hz
  rw [contribution_eq E h v x hx, bar, e]
  rfl

/-- Field integral when the test vanishes at time zero.
Contact viewed as measure on the motion group supported on stabilizer. -/
lemma contribution_field (h0 : h 0 = 0)
    (v) (x : PlacePt K) (hx : x.place ι = v) :
    let f := fun z : ZF K ι => pulse h z.1.toAdd * E.flowRep.dual.char z
    Integrable f (x.fieldContact ι) ∧
    contribution E h v = ∫ z, f z ∂x.fieldContact ι := by
  intro f
  let i := incl (KF K ι)
  have hi : MeasurableEmbedding i := measurableEmbedding_incl _
  let u := sliced (profile E h) (tr E)
  have h0' : u 1 = 0 := by
    dsimp [u]
    rw [← map_one (incl (KF K ι)), sliced_trace_incl E h]
    simp [pulse, h0]
  have hm : (x.fieldContact ι).map i =
      (absDegree v.Comp : ENNReal) • x.contact.restrict (Set.range i) := by
    rw [PlacePt.fieldContact, hx, Measure.map_smul _ hi.measurable.aemeasurable, Nat.cast_smul_eq_nsmul]
    exact congrArg _ (hi.map_comap _)
  have e : f = u ∘ i := funext fun z => (sliced_trace_incl E h z).symm
  constructor
  · rw [e, ← hi.integrable_map_iff, hm]
    exact ((regular_vanish h0').mp (ok (profile_slice_cyl ..) x).regular).restrict.smul_measure
      (ENNReal.natCast_ne_top _)
  · rw [contribution_eq E h v x hx]
    change _ * bar x u = _
    have em : ∫ z, f z ∂x.fieldContact ι = ∫ z, u z ∂((x.fieldContact ι).map i) := by
      rw [hi.integral_map, e]; rfl
    have hs : (Set.range i).indicator u = u := Set.indicator_eq_self.mpr fun z hz =>
      by_contra fun hn => hz (sliced_trace_out E h z hn)
    rw [bar_vanish _ h0', em, hm, integral_smul_measure,
      ← integral_indicator hi.measurableSet_range, hs]
    simp [Complex.real_smul]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
