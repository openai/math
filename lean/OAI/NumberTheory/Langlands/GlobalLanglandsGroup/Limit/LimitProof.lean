module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit.LimitGeometry
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.SpectralForm
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Poincare.Cuspidal
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# A weak form of limit multiplicity

For the globalization of Steinberg twists. Realizing correlations at two
places by cuspidal Poincaré series on determinant-norm quotient:
`limitMult_of_inputs`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit

open MeasureTheory.Langlands Langlands

open _root_.MeasureTheory _root_.NumberField Langlands.MGL Poincare
open scoped InnerProductSpace ComplexConjugate

section

variable {X Y : Type}

def pair (f : X → ℂ) (g : Y → ℂ) (x : X × Y) : ℂ :=
  f x.1 * g x.2

lemma pair_cont [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → ℂ} {g : Y → ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (pair f g) :=
  (hf.comp continuous_fst).mul (hg.comp continuous_snd)

lemma pair_compact [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {f : X → ℂ} {g : Y → ℂ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (pair f g) := by
  refine .of_support_subset_isCompact (hf.prod hg) ?_
  intro x hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx),
    subset_tsupport _ (right_ne_zero_of_mul hx)⟩

variable [Group X] [MeasurableSpace X]

def corr (μ : Measure X) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y, conj (f y) * f (y*x) ∂μ

lemma corr_pair [Group Y] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → ℂ) (g : Y → ℂ) (x : X) (y : Y) :
    corr (μ.prod ν) (pair f g) (x,y) = corr μ f x * corr ν g y := by
  rw [corr, corr, corr, ← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  simp only [pair, map_mul]
  exact mul_mul_mul_comm ..

lemma corr_one_pos [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [hμ : IsHaarMeasureForMapOrZero μ]
    {f : X → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f) (hn : f 1 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ corr μ f 1 = c := by
  have := hμ.haar
  simp only [corr, mul_one, Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal]
  have hc : Continuous (fun x ↦ ‖f x‖ ^ 2) := hf.norm.pow 2
  have hs := hf'.comp_left (g := fun z ↦ ‖z‖ ^ 2) (by simp)
  change HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) at hs
  have hi : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := hc.integrable_of_hasCompactSupport hs
  exact ⟨_, integral_pos_of_integrable_nonneg_nonzero hc hi
    (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)), rfl⟩

end

lemma extend_character {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] (U : OpenSubgroup X) (hU : IsCompact (U : Set X))
    (χ : U →ₜ* ℂˣ) :
    ∃ f : X → ℂ, Continuous f ∧ HasCompactSupport f ∧ f 1 ≠ 0 ∧
      ∀ u : U, ∀ x : X, f (x * u.val) = f x * χ u := by
  classical
  let f (x : X) := if h : x ∈ U then (χ ⟨x,h⟩ : ℂ) else 0
  refine ⟨f, ?_, .of_support_subset_isCompact hU ?_, ?_, ?_⟩
  · have h₁ : ContinuousOn f U := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (Units.continuous_val.comp χ.continuous).congr (fun x ↦ by symm; exact dite_eq_left x.property)
    have h₂ : ContinuousOn f (U : Set X)ᶜ :=
      continuousOn_const.congr (fun x hx ↦ dite_eq_right hx)
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact (h₁ x hx).continuousAt (U.isClopen.isOpen.mem_nhds hx)
    · exact (h₂ x hx).continuousAt (U.isClopen.isClosed.isOpen_compl.mem_nhds hx)
  · intro x hx
    exact not_not.mp fun h ↦ hx (dite_eq_right h)
  · rw [show f 1 = (χ 1 : ℂ) from dite_eq_left U.one_mem]
    exact (χ 1).ne_zero
  · intro u x
    by_cases h : x ∈ U
    · unfold f
      rw [dite_eq_left (show x * u.val ∈ U from U.mul_mem h u.property), dite_eq_left h]
      exact congrArg Units.val (map_mul χ ⟨x,h⟩ u)
    · have h' : x * u.val ∉ U := fun hx ↦ h (by
        simpa using U.mul_mem hx (U.inv_mem u.property))
      unfold f
      rw [dite_eq_right h', dite_eq_right h, zero_mul]

structure Aux (q : FinPlace ℚ) : Prop where
  right : (localHaar 2 q.Comp).IsMulRightInvariant
  test :
    ∃ U : OpenSubgroup (MGL 2 q.Comp), IsCompact (U : Set (MGL 2 q.Comp)) ∧
      ∃ χ : U →ₜ* ℂˣ, ∀ a b (h : a + b = 2), 0 < a → 0 < b →
        ∀ g : MGL 2 q.Comp, ∃ u : U,
          g * u.val * g⁻¹ ∈ (Blocks.bin a b h).unipotent q.Comp ∧ χ u ≠ 1

structure Inputs : Prop where
  discrete : Discrete
  right : Right
  finite : IsFiniteMeasure (autoMeasure 2 ℚ)
  pos : (autoMeasure 2 ℚ).IsOpenPosMeasure
  frame : Nonempty (Frame ℚ 2)
  rad : RadLaws ℚ
  aux (q : FinPlace ℚ) : Aux q

-- Cache instances used in repeated products.
local instance secGL (v : Place ℚ) :
    SecondCountableTopology (MGL 2 v.Comp) := inferInstance

local instance secShell (w : InfinitePlace ℚ) :
    SecondCountableTopology (shell w) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

local instance lcShell (w : InfinitePlace ℚ) : LocallyCompactSpace (shell w) :=
  (isClosed_eq continuous_detNorm continuous_const).locallyCompactSpace

local instance scGL (v : Place ℚ) : SigmaCompactSpace (MGL 2 v.Comp) :=
  sigmaCompactSpace_of_locallyCompact_secondCountable

local instance scShell (w : InfinitePlace ℚ) : SigmaCompactSpace (shell w) :=
  sigmaCompactSpace_of_locallyCompact_secondCountable

section

variable (d : Inputs) (p : FinPlace ℚ) (w : InfinitePlace ℚ)
  (μ : Measure (MGL 2 p.Comp)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ν : Measure (shell w)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]

include d

lemma realize_three (q : FinPlace ℚ) (hne : p ≠ q)
    (f : H p w q → ℂ) (hf : Continuous f) (hf' : HasCompactSupport f)
    {S : Set (H p w q)} (hS : IsCompact S) :
    ∃ φ : A → ℂ, IsAutoL2 φ ∧
      (∀ a z, (∀ y, f (y*a) = z * f y) → ∀ x, φ (x * assemble p w q a) = z * φ x) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ a ∈ S,
        l2Corr φ (assemble p w q a) =
          r * corr ((μ.prod ν).prod (localHaar 2 q.Comp)) f a := by
  obtain ⟨v, hv⟩ := ((Set.finite_singleton q).insert p).exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
  have := lc
  have := d.finite
  have := d.pos
  have := (d.aux q).right
  have : (μ.prod ν).IsHaarMeasure := Measure.prod.instIsHaarMeasure μ ν
  have : ((μ.prod ν).prod (localHaar 2 q.Comp)).IsHaarMeasure :=
    Measure.prod.instIsHaarMeasure _ _
  have : (μ.prod ν).IsMulRightInvariant := Measure.prod.instIsMulRightInvariant
  have : ((μ.prod ν).prod (localHaar 2 q.Comp)).IsMulRightInvariant :=
    Measure.prod.instIsMulRightInvariant
  let s := setting w d.discrete hne hv.1 hv.2
  obtain ⟨g, hg, hu, r, hr, hc⟩ := s.realize ((μ.prod ν).prod (localHaar 2 q.Comp))
    (isMean d.right) hf hf' hS
  refine ⟨_, auto _ hg, fun a z ha x ↦ ?_, r, hr, fun a ha ↦ ?_⟩
  · rw [map_mul]
    exact hu a z ha _
  · simp only [l2Corr, map_mul]
    exact hc a ha

lemma realize_two (f : MGL 2 p.Comp × shell w → ℂ)
    (hf : Continuous f) (hf' : HasCompactSupport f)
    {S : Set (MGL 2 p.Comp × shell w)} (hS : IsCompact S) :
    ∃ φ : A → ℂ, IsAutoL2 φ ∧ IsCuspidal φ ∧
      ∃ r : ℝ, 0 < r ∧ ∀ s t, (s,t) ∈ S →
        l2Corr φ (single p.toPlace s * single w.toPlace t.val) =
          r * corr (μ.prod ν) f (s,t) := by
  obtain ⟨q, hne⟩ := exists_ne p
  obtain ⟨U, hU, χ, ht⟩ := (d.aux q).test
  obtain ⟨k, hk, hk', hn, hx⟩ := extend_character U hU χ
  obtain ⟨φ, hφ, hu, r, hr, hc⟩ := realize_three d p w μ ν q hne.symm
    (pair f k) (pair_cont hf hk) (pair_compact hf' hk')
    (hS.prod (isCompact_singleton (x := 1)))
  obtain ⟨c,hc0,heck⟩ := corr_one_pos (localHaar 2 q.Comp) hk hk' hn
  refine ⟨φ, hφ, ?_, r * c, mul_pos hr hc0, ?_⟩
  · refine isCuspidal_of_type d.rad hφ.continuous hφ.rational q.toPlace (fun a b h ha hb g ↦ ?_)
    obtain ⟨u, hun, hχ⟩ := ht a b h ha hb g
    refine ⟨u, hun, χ u, (fun e ↦ hχ (Units.ext e)), ?_⟩
    have hlaw (y) : pair f k (y * (1,u.val)) = χ u * pair f k y := by
      simp only [pair, Prod.fst_mul, Prod.snd_mul, mul_one]
      rw [hx u, ← mul_assoc, mul_comm]
    simpa [assemble] using hu _ _ hlaw
  · intro s t h
    have e := hc ((s,t),1) ⟨h,rfl⟩
    rw [corr_pair, heck] at e
    simp only [assemble, map_one, mul_one] at e
    rw [e, Complex.ofReal_mul, mul_assoc, mul_comm (corr _ _ _)]

end

theorem limitMult_of_inputs (d : Inputs) : LimitMult := by
  intro p w μ _ _ ν _ _ f g hf hf' hg hg' S hS
  obtain ⟨φ, hφ, hcusp, r, hr, hc⟩ := realize_two d p w μ ν
    (pair f g) (pair_cont hf hg) (pair_compact hf' hg') hS
  obtain ⟨D⟩ := d.frame
  let z : ℂ := Real.sqrt r⁻¹
  have hz : conj z * z = (r:ℂ)⁻¹ := by
    dsimp [z]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr hr.le), Complex.ofReal_inv]
  refine ⟨D.I, D.π, fun i ↦ z • D.proj i φ, D.centered, fun s t h ↦ ?_⟩
  simp only [map_smul, inner_smul_left]
  simp only [inner_smul_right, ← mul_assoc, hz]
  have hs := (D.corr hφ hcusp
    (single p.toPlace s * single w.toPlace t.val)).mul_left (r : ℂ)⁻¹
  rw [hc s t h, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hr.ne'), corr_pair] at hs
  exact hs

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Limit
