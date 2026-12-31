module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Roll
public import OAI.NumberTheory.Langlands.TwistBy
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.TimeGroup.Open
public import OAI.NumberTheory.Langlands.HilbRep.Integrate
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import OAI.NumberTheory.Langlands.HilbRep.Cylinder
import OAI.NumberTheory.Langlands.CylExtend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coefficient graph profiles

Paper 3 §26.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open Langlands

open Langlands.TimeGroup CompactlySupported Langlands.HilbRep
open scoped ContDiff

section

variable {Z E : Type} [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Interpret a continuous coefficient-valued profile as the twist
given componentwise. -/
def sliced (b : C_c(Z, E)) : TwistBy E C_c(Z, ℂ) where
  toFun l :=
    ⟨⟨_, l.continuous.comp b.continuous⟩, b.hasCompactSupport.comp_left (map_zero l)⟩
  map_add' _ _ := by ext1; rfl
  map_smul' _ _ := by ext1; rfl

lemma sliced_apply (b : C_c(Z, E)) (l z) :
    sliced b l z = l (b z) := rfl

lemma tsupport_sliced (b : C_c(Z, E)) (l) :
    tsupport ⇑(sliced b l) ⊆ tsupport ⇑b := by
  apply closure_mono
  intro z hz h
  exact hz (by rw [sliced_apply, h, map_zero])

end

/-- Smooth time test. -/
structure TimeTest where
  val : ℝ → ℂ
  smooth : ContDiff ℝ ∞ val
  compact : HasCompactSupport val

instance : CoeFun TimeTest (fun _ => ℝ → ℂ) := ⟨TimeTest.val⟩


lemma TimeTest.continuous (h : TimeTest) : Continuous h := h.smooth.continuous

lemma TimeTest.smooth_pulse (h : TimeTest) : ContDiff ℝ ∞ (pulse h) := by
  unfold pulse
  have hc : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-x / 2)) := by fun_prop
  exact h.smooth.mul (Complex.ofRealCLM.contDiff.comp hc)

/-- The pulse convention covers all continuous compactly-supported profiles. -/
lemma pulse_onto (g : C_c(ℝ, ℂ)) :
    ∃ h : C_c(ℝ, ℂ), pulse h = ⇑g := by
  let h : C_c(ℝ, ℂ) :=
    { toFun := fun x => g x * Real.exp (x / 2)
      continuous_toFun := by fun_prop
      hasCompactSupport' := g.hasCompactSupport.mul_right }
  refine ⟨h, ?_⟩
  funext x
  change g x * Real.exp (x / 2) * Real.exp (-x / 2) = _
  rw [mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, mul_one]

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]
  {B : OpenSubgroup K} (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E]
  (h : C_c(ℝ, ℂ))

instance : Coe TimeTest C_c(ℝ, ℂ) :=
  ⟨fun h => ⟨⟨h.val, h.continuous⟩, h.compact⟩⟩

omit [T2Space K] in
variable (K) in
lemma hasCompactSupport_test :
    HasCompactSupport (fun z : TimeGroup K => pulse h z.1.toAdd) := by
  have ht : IsCompact (tsupport (fun x : Multiplicative ℝ => pulse h x.toAdd)) :=
    hasCompactSupport_pulse h.hasCompactSupport
  exact .of_support_subset_isCompact (ht.prod isCompact_univ)
    (fun _ hz => ⟨subset_tsupport _ hz, Set.mem_univ _⟩)

/-- Graph profile: extend by zero from the open subgroup. -/
@[no_expose] def profile : C_c(TimeGroup K, EndC E) where
  toFun z := pulse h z.1.toAdd • extend B (fun y => E.ρ y⁻¹) z
  continuous_toFun :=
    ((continuous_pulse h.continuous).comp continuous_fst.toAdd).smul
      E.cylSmooth_ρ.comp_inv.extend.continuous
  hasCompactSupport' := (hasCompactSupport_test K h).smul_right

lemma profile_eq (z) :
    profile E h z = pulse h z.1.toAdd • extend B (fun y => E.ρ y⁻¹) z := by rfl

lemma profile_cyl (f : TimeTest) : CylTest (profile E f) :=
  (cylTest_of_time f.smooth_pulse (hasCompactSupport_pulse f.compact)).smul_right
    E.cylSmooth_ρ.comp_inv.extend

lemma profile_slice_cyl (f : TimeTest) (l) : CylTest (sliced (profile E f) l) :=
  (profile_cyl E f).clm (l.restrictScalars ℝ)

lemma profile_incl (z) :
    profile E h (incl B z) = pulse h z.1.toAdd • E.ρ z⁻¹ := by
  rw [profile_eq, extend_incl]
  rfl

lemma profile_out (z : TimeGroup K) (hz : z.2 ∉ B) :
    profile E h z = 0 := by rw [profile_eq, extend_eq_zero _ _ hz, smul_zero]


lemma time_mem_of_profile (z : TimeGroup K)
    (hz : z ∈ tsupport ⇑(profile E h)) : z.1.toAdd ∈ tsupport ⇑h := by
  let f (z : TimeGroup K) := z.1.toAdd
  change z ∈ f ⁻¹' tsupport ⇑h
  refine closure_minimal ?_ ((isClosed_tsupport _).preimage (by unfold f; fun_prop)) hz
  intro z hz
  have hin : z.2 ∈ B := by
    by_contra hno
    exact hz (profile_out E h _ hno)
  obtain ⟨x,rfl⟩ := (mem_range_incl B _).mpr hin
  apply subset_closure
  intro he
  change h x.1.toAdd = 0 at he
  exact hz (by rw [profile_incl, pulse, he, zero_mul, zero_smul])

/-- Transformation rule with independent compact actions. -/
lemma profile_invariant (r : Fin 2 → B) (z) :
    atEnds E 0 1 r
      (profile E h (incl B (atZero (r 0)) * z * (incl B (atZero (r 1)))⁻¹)) =
      profile E h z := by
  by_cases hz : z.2 ∈ B
  · obtain ⟨x,rfl⟩ := (mem_range_incl B _).mpr hz
    rw [← map_inv, ← map_mul, ← map_mul, profile_incl, profile_incl, map_smul]
    rw [show (atZero (r 0) * x * (atZero (r 1))⁻¹).1 = x.1 by simp [atZero]]
    congr 1
    change E.ρ (atZero (r 1))⁻¹ * (E.ρ _ * E.ρ (atZero (r⁻¹ 0))⁻¹) = _
    rw [show atZero (r⁻¹ 0) = (atZero (r 0))⁻¹ by simp [atZero], ← map_mul, ← map_mul]
    congr 1
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  · rw [profile_out E h z hz, profile_out, map_zero]
    change ((r 0 : K) * z.2 * (r 1 : K)⁻¹) ∉ B
    intro hz'
    exact hz ((B.mul_mem_cancel_left (r 0).prop).mp
      ((B.mul_mem_cancel_right (B.inv_mem (r 1).prop)).mp hz'))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
