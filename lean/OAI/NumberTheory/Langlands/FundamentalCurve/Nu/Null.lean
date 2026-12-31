module

public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullFiniteContact.FiniteContact
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure
import OAI.NumberTheory.Langlands.LocalArcExists
import OAI.NumberTheory.Langlands.Ram.BigJump
import OAI.NumberTheory.Langlands.SU2.PoissonTransform

/-!
# Time-zero gal-trivial part is null, finite place
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open TimeGroup _root_.NumberField _root_.MeasureTheory Set

namespace Nu

open MeasureTheory.Langlands
open WeilDegree UpperRam

private theorem null_one {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (S : Subgroup G)
    (h : (S : Set G).Infinite) : subHaar S {1} = 0 := by
  by_contra hn
  apply (measure_ne_top (subHaar S) (S : Set G))
  apply h.meas_eq_top
  refine ⟨_,hn,fun x hx => ?_⟩
  conv_rhs => rw [← map_mul_subHaar (show x ∈ S from hx), Measure.map_apply (by fun_prop)
    (measurableSet_singleton _)]
  exact measure_mono (by simp)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [FullLocal K] [FullLocalLaws K] [FullFiniteContact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} (P : Prolong K ι v)

/-- The Haar parts in the regular and wild formulas have
infinite Galois image, even at each positive depth. -/
theorem null_finite :
    P.fieldContact {z | ZF.gal K ι z = 1 ∧ z.1 = 1} = 0 := by
  let f := (LocalWeil.toGalois v.Comp).comp P.proj
  let A := f ⁻¹' {1}
  have hA : MeasurableSet A := (isClosed_singleton.preimage f.continuous).measurableSet
  have h0 (r : ℝ) (hr : 0 ≤ r) : subHaar (ram r) A = 0 := by
    borelize (AbsGal v.Comp)
    have hf : Measurable f := f.continuous.measurable
    rw [show A = f ⁻¹' {1} from rfl, ← Measure.map_apply hf
      (measurableSet_singleton _), map_subHaar f (compact_ram _ _), FullLocalRam.proj P]
    apply null_one
    apply infinite_coe_iff.mp
    have h := Subgroup.relIndex_eq_zero_of_le_left bot_le
      (Ram.relIndex_upper_zero v.Comp hr (lt_add_one _))
    rw [Subgroup.relIndex_bot_left, Nat.card_eq_zero] at h
    exact h.resolve_left (not_isEmpty_of_nonempty _)
  have hr : regSlice P.W 0 (A ×ˢ univ) = 0 := by
    simp only [regSlice, Nat.cast_zero, zero_mul, neg_zero, zero_div, Real.exp_zero]
    have := SU2.probability_poissonMeasure (right_mem_Icc.mpr zero_le_one)
    apply nonpos_iff_eq_zero.mp
    refine (Measure.prod_prod_le _ _).trans ?_
    simp [degHaar, ← ram_zero, h0]
  have hw : wildMeasure P.W A = 0 := by
    rw [wildMeasure_apply _ hA]
    exact lintegral_eq_zero_of_ae_eq_zero ((ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
      h0 r (le_of_lt hr))

  have hk : kernelSlice P.W 0 (A ×ˢ univ) = 0 := by
    rw [kernelSlice, ite_eq_left rfl, Measure.add_apply, hr, zero_add,
      Measure.map_apply (by fun_prop) (hA.prod MeasurableSet.univ)]
    exact measure_mono_null (fun x hx => hx.1) hw
  let B := {z | ZF.gal K ι z = 1}
  have hB : MeasurableSet B := (isClosed_eq (ZF.gal K ι).continuous continuous_const).measurableSet
  change P.fieldContact (B ∩ {z | z.1 = 1}) = 0
  have he := FullFiniteContact.formula P 0
  simp only [Nat.cast_zero,zero_mul] at he
  rw [← Measure.restrict_apply hB]
  change (P.fieldContact.restrict {z | z.1.toAdd = 0}) B = 0
  rw [he, Measure.smul_apply, mapOffOne, Measure.restrict_apply hB, mapOrZero_eq_map (by fun_prop),
    Measure.map_apply (by fun_prop) (hB.inter (measurableSet_singleton _).compl)]
  have hsub : P.locFin ⁻¹' (B ∩ {1}ᶜ) ⊆ A ×ˢ univ := by
    rintro x ⟨hx,-⟩
    change ZF.gal K ι (P.locFin x) = 1 at hx
    rw [P.gal_locFin, ← map_one P.loc.galMap] at hx
    exact ⟨P.galMap_loc_injective hx,trivial⟩
  rw [measure_mono_null hsub hk,smul_zero]

end Nu

end OAI.NumberTheory.Langlands.FundamentalCurve
