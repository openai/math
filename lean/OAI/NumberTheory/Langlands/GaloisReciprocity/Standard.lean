module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Analytic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.BZ.Classification
public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WeakRec.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RecMatch.Match
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Globalization.Global
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.Weight
import OAI.NumberTheory.Langlands.Param.Correction
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Isobar.ParamsBasic

/-!
# Comparing conductor for the Hasse–Weil argument via LLC

Use LLC epsilon compatibility and compare exponents at each finite place.
First need the Artin formula for the exponent on the parameter side.
Here we bootstrap from P6 matching conductors on unitary supercuspidals,
using the Weil-part exponent lemma from P6.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Standard

open GlobalLanglandsGroup FiniteRS BZ

variable [LocalReciprocityGL]

section Local

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [ScRec.Formal K]

open ScRec

private lemma eps_std (r : ScRec K) (hr : localRec = r.extend) (P : WDParam K) :
    parameterEpsilon (stdCharacter K) P = r.std P := by
  have R := LocalReciprocityGL.isRec K
  obtain ⟨π, rfl⟩ := R.bijective.surjective P
  have h := LocalReciprocityGL.epsilon (stdCharacter_ne_one K) π (.ofChar 1)
  rw [R.ofChar, LocalChar.toParam_one, Param.one_sp_zero, mul_one] at h
  rw [h, hr, std, pre_extend]

variable [PairTheory] [Classification K] [LocalReciprocity]

private lemma exponent {r : ScRec K} (hr : localRec = r.extend) (hc : r.Conducts)
    (P : WDParam K) :
    (parameterEpsilon (stdCharacter K) P).HasExponent (weight P) := by
  have h := hc.hasExponent P.weilPart
  rw [← eps_std r hr, parameterEpsilon, Param.monodromyCorrection_sp_zero, mul_one,
    Param.weilPart_sp_zero] at h
  have m := P.hasDegree_monodromyCorrection
  change P.monodromyCorrection.HasExponent (Real.log (resCard K) * _) at m
  unfold parameterEpsilon
  convert h.mul m using 1
  rw [weight, weight, Param.artin_sp_zero, Param.dim_sp, Param.dim_weilPart,
    Nat.zero_add, mul_one, Param.artin]
  push_cast
  ring

private lemma local_artin {r : ScRec K} (hr : localRec = r.extend) (hc : r.Conducts)
    (π τ : Irr K) :
    (localRec π * localRec τ).artin = (pairConductor π τ : ℝ) := by
  have h := exponent hr hc (localRec π * localRec τ)
  have ne := stdCharacter_ne_one K
  rw [LocalReciprocityGL.epsilon ne, weight, Param.dim_mul,
    (LocalReciprocityGL.isRec K).dim, (LocalReciprocityGL.isRec K).dim] at h
  have eq := h.unique (PairFactors.degree ne π τ)
  have n : Real.log (resCard K) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast one_lt_resCard K)).ne'
  rw [mul_right_inj' n] at eq
  push_cast at eq
  rwa [← mul_assoc, add_left_inj] at eq

end Local

variable {F : Type} [Field F] [NumberField F]

/-- Identify conductor for a local pair. -/
lemma artin (v : FinPlace F) (g : Globalization F)
    (Z : Type) [Group Z] [TopologicalSpace Z] [GalCompact Z]
    [HasLoc Z] [HasCoeff Z] [WeakRec Z] [RecMatch Z]
    [ScRec.Formal v.Comp] [PairTheory] [Classification v.Comp] [LocalReciprocity]
    (π τ : Irr v.Comp) :
    (localRec π * localRec τ).artin = (pairConductor π τ : ℝ) := by
  let e : ClosureHom ℚ F := .of (algebraMap ℚ F)
  obtain ⟨w, hw, hc⟩ := WeakRec.finite (K := Z) e v
  obtain ⟨r, _, hr⟩ := localRec_spec (LocalReciprocityGL.canonical v.Comp).sc.exists
  refine local_artin hr (fun σ => ?_) π τ
  have : NeZero σ.rank := ⟨σ.pos.ne'⟩
  obtain ⟨A, h, _⟩ := g.single v σ
  have same := (RecMatch.loc (K := Z) e A v).symm.trans (hw A)
  rw [h, hr, ScRec.Formal.usc, ScRec.Formal.usc] at same
  rw [same, hc σ]

variable [ParamFamily.EulerTheory]
  (ha : ∀ (v : FinPlace F) (π τ : Irr v.Comp),
    (localRec π * localRec τ).artin = (pairConductor π τ : ℝ))
include ha

private lemma compare {n m : ℕ} (π : AutoFamily F n) (τ : AutoFamily F m)
    (h : (π.params * τ.params).AlmostUnramified) :
    π.pair τ = (π.params * τ.params).euler := by
  apply EulerData.ext
  · funext v
    exact ((LocalReciprocityGL.isRec v.Comp).roots _ _).symm
  · rfl
  · have a (v) : ((π.params * τ.params).finite v).artin = (π.pairConductor τ v : ℝ) :=
      ha v _ _
    rw [AutoFamily.pair_conductor, ParamFamily.eulerLaws.conductor_eq h]
    simp only [a, Real.rpow_intCast]
    rfl

lemma isobar (hu : ∀ A : Isobar F, A.params.AlmostUnramified)
    (ht : (UCusp.trivial F).params = 1) (A : Isobar F) :
    A.standardData = A.params.euler := by
  induction A using Multiset.induction_on with
  | empty =>
    rw [Isobar.params_zero, ParamFamily.eulerLaws.euler_zero]
    simp [Isobar.standardData, Isobar.pair]
  | cons p A ih =>
    have hp := hu (.of p.cusp)
    rw [Isobar.params_of] at hp
    rw [Isobar.params_cons, ParamFamily.eulerLaws.euler_add hp (hu A), ← ih]
    have e : p.cusp.pair (UCusp.trivial F) = p.cusp.params.euler := by
      unfold UCusp.params at ht
      rw [UCusp.pair, compare ha]
      · rw [ht, mul_one]
      · rw [ht, mul_one]; exact hp
    rw [← e]
    simp [Isobar.standardData, Isobar.pair, Isobar.of, TotalCusp.of]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Standard
