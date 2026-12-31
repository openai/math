module

public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.DensitySample
import OAI.NumberTheory.Langlands.SparseBasic

/-!
# First traces outside the sample
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open Langlands

open _root_.Filter _root_.NumberField Asymptotics

/-- Conclusion of constituents `thm:fr-sparse`, first traces outside the sample.
Use with `omit_primes`: we may thin the sample by omitting primes counting
$O(x^{1-ε})$. -/
def Outside : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    {E : Type} [Field E] [NumberField E] {i : E →+* QpBar p}
    {S : Set (FinPlace F)} (_ : X.TraceOK) (_ : SampleSet S (fun j => (j : ℝ)))
    {C B : ℝ} (_ : 0 ≤ C) (_ : 0 ≤ B),
    (∀ᶠ v in cofinite ⊓ 𝓟 S, ∃ t : 𝓞 E, X.aFrobTrace v = i t ∧
      ∀ σ : E →+* ℂ, ‖σ t‖ ≤ B * (v.q : ℝ) ^ C) →
    ∀ v, X.BigGood v → ∃ t : 𝓞 E, X.aFrobTrace v = i t

private theorem extend {p : ℕ} [Fact p.Prime]
    {E : Type} [Field E] [NumberField E] (i : E →+* QpBar p)
    (j : E →ₐ[ℚ] AlgClosure ℚ) :
    ∃ ι : AlgClosure ℚ →+* QpBar p, ∀ x, ι (j x) = i x := by
  let := i.toAlgebra
  let := j.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E (AlgClosure ℚ) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let f : AlgClosure ℚ →ₐ[E] QpBar p := IsAlgClosed.lift
  exact ⟨f.toRingHom, f.commutes⟩

theorem outside_of_recognition [RecognitionTheorem] : Outside := by
  intro F _ _ p _ X E _ _ i S hx hs C B hc hb h v hv
  let j : E →ₐ[ℚ] AlgClosure ℚ := IsAlgClosed.lift
  obtain ⟨ι, hι⟩ := extend i j
  have ha : X.SparseArithmeticBound ι j.fieldRange C := by
    have he : FiniteDimensional ℚ j.fieldRange := by
      change FiniteDimensional ℚ (LinearMap.range j.toLinearMap)
      infer_instance
    apply FRep.SparseArithmeticBound.of_eventually he hc hs Nat.mono_cast
      natCast_sample_gap (fun _ => 1) (isLittleO_log_const 1) hb
    filter_upwards [h] with w hw
    obtain ⟨t, ht, hn⟩ := hw
    refine ⟨one_pos, j t, ⟨_, rfl⟩, by rw [ht, hι], ?_, (allNormLe_iff.mpr hn).map j⟩
    rw [Nat.cast_one, one_mul]
    exact IsIntegral.map j t.property
  have r := RecognitionTheorem.sparse hx ha
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := FRep.descent_aFrobTrace_of_roots (r.roots hv)
  have e : X.aFrobTrace v = i t := ht.trans (hι _)
  have hi : IsIntegral ℤ (i t) := e ▸ FRep.integral_aFrobTrace_of_roots (r.integral _ hv)
  exact ⟨⟨t, (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp hi⟩, e⟩

theorem sample_all_good {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)} (hx : X.TraceOK) :
    SampleSet {v | X.BigGood v ∧ v.q = v.p.val} (fun j => (j : ℝ)) :=
  SampleSet.of_degreeOne tendsto_natCast_atTop_atTop (fun _ hv => hv.2)
    (hx.eventually_bigGood.degreeOne.and eventually_degreeOne)

/-- One may omit all places over primes with a power-saving estimate. -/
theorem omit_primes {F : Type} [Field F] [NumberField F] {S : Set (FinPlace F)} {u : ℕ → ℝ}
    (hs : SampleSet S u)
    {P : Set Nat.Primes} {ε : ℝ} (he : 0 < ε)
    (h : (fun x : ℝ => ({p : Nat.Primes | (p.val : ℝ) ≤ x ∧ p ∈ P}.ncard : ℝ))
      =O[atTop] (fun x : ℝ => x ^ (1 - ε))) :
    SampleSet (S ∩ {v | v.p ∉ P}) u := by
  have hp : Pᶜ ∈ powerSaving := mem_powerSaving_iff.mpr ⟨ε, he, by simpa using h⟩
  exact hs.inter_primeDensity <|
    FinPlace.tendsto_primeDensity (primeDensity_le_powerSaving hp)

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
