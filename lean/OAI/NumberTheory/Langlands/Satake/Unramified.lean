module

public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import OAI.NumberTheory.Langlands.MerUnits.LocalFinite
public import OAI.NumberTheory.Langlands.MGL.Ratios
public import OAI.NumberTheory.Langlands.AddCharacter.Whittaker
public import OAI.NumberTheory.Langlands.MGL.UnipQ
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
public import OAI.NumberTheory.Langlands.RS.IntegralFE

/-!
# Unramified Whittaker functions and Rankin–Selberg integrals (interface)

Both equal and adjacent rank. No irreducibility or unitarity assumption:
just use minuscule eigenfunctions and Whittaker covariance with an additive
character of conductor exponent zero.
-/

@[expose] public section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Satake

open Extensions

open MGL RS

/-- A uniform growth exponent given crude bounds on root sizes
(`|a|, |a|⁻¹ ≤ q^b`). -/
def growthExponent (n b : ℕ) : ℕ :=
  (n+1) * ((b+2) * n) + b * n + n

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- A spherical Whittaker eigenfunction. -/
structure SphWh (ψ : AddCharacter K) (A : Multiset ℂ) (W : MGL n K → ℂ) : Prop where
  nontriv : ψ ≠ 1
  conductor : ψ.conductor = 0
  wh : ψ.IsWhittaker W
  eigen : HasEigen A W

/-- Estimates and nonvanishing consequence. -/
structure WhEst (A : Multiset ℂ) (W : MGL n K → ℂ) : Prop where
  zero : W 1 = 0 → W = 0
  ratios (a : Fin n → Kˣ) : W (diag a) ≠ 0 → ratios a = 1
  bound (b : ℕ) (ha : ∀ z ∈ A, ‖z‖ ≤ (resCard K : ℝ) ^ b)
    (ha' : ∀ z ∈ A, ‖z⁻¹‖ ≤ (resCard K : ℝ) ^ b) (a : Fin n → Kˣ) :
      ‖W (diag a)‖ ≤ ‖W 1‖ * diagWeight a ^ growthExponent n b

/-- Unramified Whittaker results. -/
class Unramified : Prop where
  est {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} {A : Multiset ℂ} {W : MGL n K → ℂ} :
      SphWh ψ A W → WhEst A W
  integral {m : ℕ} (hm : 0 < m) {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
    (b : Balanced) {ψ : AddCharacter K} {A B : Multiset ℂ}
    {W : MGL (b.rank m) K → ℂ} {W' : MGL m K → ℂ}
    (hw : SphWh ψ A W) (hw' : SphWh ψ⁻¹ B W')
    (hvol : (stdCharacter K).haar (integers K) = 1)
    {Φ : (Fin m → K) → ℂ} (hΦ : b = .equal →
      Φ = {x | ∀ i, x i ∈ integers K}.indicator (fun _ => 1))
    {s : ℂ} (hs : ∀ a ∈ A.tensor B, ‖a‖ < (resCard K : ℝ) ^ s.re) :
      Integrable (bFn b W W' Φ s) (unipLocalQ m K) ∧
      bIntegral b (unipLocalQ m K) W W' Φ s =
        W 1 * W' 1 * MerUnits.ofRoots (resCard K) (A.tensor B) s

lemma SphWh.est [Unramified] {ψ : AddCharacter K} {A : Multiset ℂ} {W : MGL n K → ℂ}
    (h : SphWh ψ A W) : WhEst A W :=
  Unramified.est h

open Filter

private lemma eventually_small {q : ℕ} (hq : 1 < q) (A : Multiset ℂ) :
    ∀ᶠ s in comap Complex.re atTop, ∀ a ∈ A, ‖a‖ < (q : ℝ) ^ s.re := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih =>
    have ht : Tendsto (fun s : ℂ => (q : ℝ) ^ s.re) (comap Complex.re atTop) atTop :=
      (tendsto_rpow_atTop_of_base_gt_one _ (by exact_mod_cast hq)).comp tendsto_comap
    simp only [Multiset.mem_cons, forall_eq_or_imp]
    exact (ht.eventually (eventually_gt_atTop ‖a‖)).and ih

lemma Unramified.isIntegral [Unramified] {m : ℕ} (hm : 0 < m)
    [MeasurableSpace K] [BorelSpace K]
    (b : Balanced) {ψ : AddCharacter K} {A B : Multiset ℂ}
    {W : MGL (b.rank m) K → ℂ} {W' : MGL m K → ℂ}
    (hw : SphWh ψ A W) (hw' : SphWh ψ⁻¹ B W')
    (hvol : (stdCharacter K).haar (integers K) = 1)
    {Φ : (Fin m → K) → ℂ} (hΦ : b = .equal →
      Φ = {x | ∀ i, x i ∈ integers K}.indicator (fun _ => 1)) :
    IsIntegral b (unipLocalQ m K) W W' Φ
      ((W 1 * W' 1) • (MerUnits.ofRoots (resCard K) (A.tensor B) : Mer)) := by
  have hq := one_lt_resCard K
  filter_upwards [eventually_small hq (A.tensor B)] with s hs
  obtain ⟨hi,he⟩ := integral hm b hw hw' hvol hΦ hs
  refine ⟨hi, (Mer.Reg s).smul_mem ?_ _, ?_⟩
  · rw [MerUnits.val_mem_Reg, MerUnits.ord_ofRoots_eq_zero hq hs]
  · rw [Mer.smul_apply, he]
    rfl

end OAI.NumberTheory.Langlands.Satake
