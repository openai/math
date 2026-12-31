module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Frets
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# From projected costs to a print
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


open Crystal MeasureTheory

/-- RN fraction equal to prescribed values on the two saturated regions. -/
private lemma fraction {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsFiniteMeasure ν] (le : μ ≤ ν)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B) (sub : A ⊆ B)
    (lo : μ A = ν A) (hi : μ Bᶜ = 0) :
    ∃ f : α → ℝ, Measurable f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∈ A, f x = 1) ∧ (∀ x ∉ B, f x = 0) ∧ (∀ s, ∫ x in s, f x ∂ν = μ.real s) := by
  have : IsFiniteMeasure μ := ⟨(le _).trans_lt (measure_lt_top _ _)⟩
  let r (x : α) := (μ.rnDeriv ν x).toReal
  have m : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have lo' (x) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hi' : ∀ᵐ x ∂ν, r x ≤ 1 :=
    (Measure.rnDeriv_le_one_of_le le).mono fun _ h =>
      (ENNReal.toReal_mono ENNReal.one_ne_top h).trans_eq ENNReal.toReal_one
  have i : Integrable r ν := by
    apply (integrable_const (1:ℝ)).mono m.aestronglyMeasurable
    exact hi'.mono fun x h => by simpa [Real.norm_eq_abs, abs_of_nonneg (lo' x)] using h
  have mass (s) : ∫ x in s, r x ∂ν = μ.real s :=
    Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le le) _

  have eqA : ∀ᵐ x ∂ν, x ∈ A → 1 - r x = 0 := by
    apply (ae_restrict_iff' hA).mp
    have hn : 0 ≤ᵐ[ν.restrict A] fun x => 1 - r x :=
      ae_restrict_of_ae (hi'.mono fun _ hx => sub_nonneg.mpr hx)
    apply (integral_eq_zero_iff_of_nonneg_ae hn ((integrable_const _).sub i.restrict)).mp
    rw [integral_sub (integrable_const _) i.restrict, mass, setIntegral_const]
    simp [measureReal_def, lo]
  have eqB : ∀ᵐ x ∂ν, x ∉ B → r x = 0 := by
    apply (ae_restrict_iff' hB.compl).mp
    apply (integral_eq_zero_iff_of_nonneg_ae (.of_forall lo') i.restrict).mp
    rw [mass, measureReal_def, hi, ENNReal.toReal_zero]
  classical
  let f (x) := if x ∈ A then 1 else if x ∈ B then min (r x) 1 else 0
  refine ⟨f, Measurable.ite hA measurable_const
    (Measurable.ite hB (m.min measurable_const) measurable_const),
    ?_, fun _ h => ite_eq_left h, ?_, ?_⟩
  · intro x; simp only [f]; split_ifs <;> simp [lo']
  · intro x hx
    simp [f, hx, show x ∉ A from fun h => hx (sub h)]
  · intro s
    rw [← mass]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [hi', eqA, eqB] with x h ha hb
    simp only [f]
    split_ifs with a b
    · exact sub_eq_zero.mp (ha a)
    · exact min_eq_left h
    · exact (hb b).symm

variable {C : Ac} [Abel C] [EMeasured C] {X : C}
  {ι : Type} [Fintype ι]

structure Tone (x : Screen ι X) (d : Sb X) (a b : ℝ) (p : (ι → ℝ) → ℝ) : Prop where
  meas : Measurable p
  range (w) : p w ∈ Icc 0 1
  lo {w} : w ∈ simplex 1 a → p w = 1
  hi {w} : w ∉ simplex 1 b → p w = 0
  price {s} : MeasurableSet s → x.u * ∫ w in s, p w = ((elen _).eGap d (x.mask sᶜ)).toReal

variable {x : Screen ι X} {d : Sb X} {a b : ℝ}

lemma Frays.tone (f : Frays x d) (hab : a ≤ b) (hb : b ≤ x.B)
    (lo : x.mask (simplex 1 a) ≤ d) (hi : d ≤ x.mask (simplex 1 b)) :
    ∃ p, Tone x d a b p := by
  obtain ⟨μ, le, hμ⟩ := f.read
  have ha := measurableSet_simplex (1 : ι → ℝ) a
  have hc := measurableSet_simplex (1 : ι → ℝ) b
  have ea : μ (simplex 1 a) = field x (simplex 1 a) := by
    have cover : d ⊔ x.mask (simplex 1 a)ᶜ = x.hi := by
      refine le_antisymm (sup_le f.hi (x.le_hi ha.compl)) ?_
      have hu := x.union ha ha.compl
      rw [union_compl_self] at hu
      exact hu.trans_le (sup_le_sup lo le_rfl)

    rw [hμ _ ha, field_eq _ ha, ← x.eGap_compl ha, ← cover,
      (elen _).eGap_sup_left _ le_rfl]
  have ec : μ (simplex 1 b)ᶜ = 0 := by
    rw [hμ _ hc.compl, compl_compl, (elen _).eGap_of_le hi]
  obtain ⟨p, m, range, hp, hq, mass⟩ := fraction μ (field x) le ha hc (simplex_mono _ hab) ea ec
  refine ⟨p, m, range, hp _, hq _, ?_⟩
  intro s hs
  rw [← hμ _ hs, ← measureReal_def, ← mass, field, Measure.restrict_smul, integral_smul_measure,
    Measure.restrict_restrict hs, ENNReal.toReal_ofReal x.u_pos.le, smul_eq_mul]
  congr 1
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs inter_subset_left fun w hw =>
    hq w fun hg => hw.2 ⟨hw.1, simplex_mono _ hb hg⟩

variable {p : (ι → ℝ) → ℝ}

lemma Tone.mass (h : Tone x d a b p) :
    x.u * ∫ w, p w = ((elen _).eGap d x.lo).toReal := by
  rw [← setIntegral_univ, h.price MeasurableSet.univ, compl_univ]
  rfl

lemma Tone.cost (h : Tone x d a b p) {s} (hs : MeasurableSet s) (hg : s ⊆ x.region) :
    x.cost d s = ⨍ w in s, p w := by
  rw [Screen.cost, ← h.price hs, Screen.size, inter_eq_self_of_subset_left hg,
    mul_div_mul_left _ _ x.u_pos.ne', average_eq, measureReal_restrict_apply MeasurableSet.univ,
    univ_inter, smul_eq_mul, div_eq_inv_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
