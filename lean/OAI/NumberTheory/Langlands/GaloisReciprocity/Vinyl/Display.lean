module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Disc
public import OAI.NumberTheory.Langlands.GaloisReciprocity.ThresholdLiteral
public import OAI.NumberTheory.Langlands.ResRing
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Length
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.URep.Pullback

/-!
# Vinyl outcome from the parameter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
open _root_.Filter Function GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

def Good (X : URep (ZF K (.id ℚ))) (w : FinPlace ℚ) : Prop :=
  goodAt K (.id ℚ) w {g | X.act (1, g) = 1}

variable (X : URep (ZF K (.id ℚ))) {E : Type} [Field E] [NumberField E]

/-- All the quantitative finite-group properties as well as the trace readings. -/
structure Display (v : FinPlace E) (φ : v.Comp →+* ℂ)
    (k : ℕ) (d : Disc (ResRing v.Comp k)) : Prop where
  even : (∀ g, X.char g⁻¹ = X.char g) → d.Even
  small : d.Small (X.dim ^ 2) (Nat.card (GL (Fin X.dim) (ResRing v.Comp k)))
  unram (w : FinPlace ℚ) : Good X w → w.p ≠ v.p → d.Unram w
  sound (w : FinPlace ℚ) : Good X w → w.p ≠ v.p →
    ∀ z ∈ frobs K (.id ℚ) w, ∀ j : ℤ,
      ∃ x : integers v.Comp,
        φ x = X.char (z ^ j) ∧ integers.reduce v.Comp k x = d.sound w j

/-- Standalone finite quotient, even for the un-enlarged trace field;
even just assuming trace containment on some cofinite set. -/
def Discs (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [HasLoc K] : Prop :=
  (∀ w : FinPlace ℚ, (frobs K (.id ℚ) w).Nonempty) ∧
  ∀ X : URep (ZF K (.id ℚ)),
    (∀ σ, KillsReal X σ) →
    (∀ᶠ w in cofinite, Good X w) ∧
    (∃ E₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ E₀ ∧
      ∀ w, Good X w → ∀ z ∈ frobs K (.id ℚ) w, ∀ j : ℤ, X.char (z ^ j) ∈ E₀) ∧
    ∀ (E : Type) [Field E] [NumberField E] (i : E →+* ℂ),
      (∀ᶠ w in cofinite, ∀ z ∈ frobs K (.id ℚ) w, X.char z ∈ Set.range i) →
      ∀ v : FinPlace E, ∃ φ : v.Comp →+* ℂ, φ.comp (algebraMap E v.Comp) = i ∧
        ∀ k : ℕ, ∃ d, Display X v φ k d

/-- Filter-free spelling: when a power trace lies in E, it's v-integral with
reduction the indicated finite-table sound. -/
theorem Display.in_E {i : E →+* ℂ} {v : FinPlace E} {φ : v.Comp →+* ℂ}
    (ext : φ.comp (algebraMap E v.Comp) = i) {k d} (h : Display X v φ k d)
    (w : FinPlace ℚ) (hw : Good X w) (ne : w.p ≠ v.p)
    (z) (hz : z ∈ frobs K (.id ℚ) w) (j : ℤ)
    (a : E) (ea : X.char (z^j) = i a) :
    ∃ x : integers v.Comp, ↑x = algebraMap E v.Comp a ∧
      integers.reduce v.Comp k x = d.sound w j := by
  obtain ⟨x,e,r⟩ := h.sound w hw ne z hz j
  exact ⟨x, φ.injective (by rw [e, ea, ← ext]; rfl), r⟩

/-! Composition length. -/

open IsLocalRing

-- adapted from bound in Inverse.InterpolationLiteral (converse)
private theorem length_bound {O M : Type} [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] [AddCommGroup M] [Module O M] [Finite M]
    (n : ℕ) (h : Nat.card M ≤ Nat.card (ResidueField O) ^ n) :
    Module.length O M ≤ n := by
  induction n generalizing M with
  | zero =>
    rcases subsingleton_or_nontrivial M with h'|_
    · simp
    · exact False.elim ((not_lt_of_ge (show Nat.card M ≤ 1 by simpa using h))
        Finite.one_lt_card)
  | succ n ih =>
    rcases subsingleton_or_nontrivial M with h'|_
    · simp
    obtain ⟨S,hS⟩ : ∃ S : Submodule O M, IsCoatom S := IsCoatomic.exists_coatom _
    have hs := isSimpleModule_iff_isCoatom.mpr hS
    obtain ⟨I, hI, e⟩ := isSimpleModule_iff_quot_maximal.mp hs
    obtain rfl := eq_maximalIdeal hI
    rw [S.card_eq_card_quotient_mul_card, Nat.card_congr e.some.toEquiv, pow_succ', mul_comm (Nat.card S)] at h
    rw [Module.length_eq_add_of_exact S.subtype S.mkQ S.subtype_injective S.mkQ_surjective
      (LinearMap.exact_subtype_mkQ S), Module.length_eq_one_iff.mpr hs, Nat.cast_succ]
    exact add_le_add_left (ih ((Nat.mul_le_mul_left_iff (Nat.card_pos (α := ResidueField O))).mp h)) _

variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {k : ℕ} (d : Disc (ResRing L k)) {r N : ℕ}

theorem Disc.length_restrict (h : d.Small r N) :
    Module.length (integers L) ((rows d.c).restrictScalars (integers L)) ≤
      ((k * r : ℕ) : ℕ∞) := by
  apply length_bound
  have b := h.bound
  rw [ResRing.card, ← pow_mul] at b
  exact b

theorem Disc.length (h : d.Small r N) :
    Module.length (ResRing L k) (rows d.c) ≤ ((k * r : ℕ) : ℕ∞) :=
  (Submodule.length_le_length_restrictScalars (integers L) _).trans (d.length_restrict h)

/-! Input housekeeping as for Threshold. -/

theorem good_iff (w) : Good X w ↔ X.toParam.GoodAt w := by
  change goodAt _ _ _ {g | (1,g) ∈ X.rep.ρ.ker} ↔
      goodAt _ _ _ {g | (1,g) ∈ X.toParam.ker}
  rw [Param.ker_eq_of_iso _ _ X.rep_toParam]

open ArchBlock

variable [HasLoc K]

omit [Stabilizers K] in
private theorem shape (σ) (hR : KillsReal X σ)
    (a : ℤ × ℂ) (ha : a ∈ X.toParam.archWeights σ) :
    ∃ m : ℤ, a = (2*m,0) := by
  let f := polar K (.id ℚ) σ
  have h : weightParam a ≤ X.toParam.comp f := (Param.mem_weights ..).mp ha
  have kill (u : ℂˣ) (hu : ∃ r : ℝ, u.val = (r : ℂ)) : weightChar a u = 1 := by
    have k : u ∈ (X.toParam.comp f).ker := X.toParam.comap_ker_le f (by
      change f u ∈ X.toParam.ker
      rw [Param.ker_eq_of_iso _ _ X.rep_toParam]
      exact hR u hu)
    obtain ⟨P,e⟩ := exists_add_of_le h
    rw [e, Param.ker_add] at k
    have e := ((weightParam a).mem_ker_iff u).mp k.1 1
    rwa [mul_one, char_weightParam, char_weightParam, weightChar_one] at e
  have ev : Even a.1 := by
    have hm : (-1 : ℂ) ^ a.1 = 1 := by
      simpa [weightChar] using kill (-1) ⟨-1, by simp⟩
    by_contra odd
    rw [(Int.not_even_iff_odd.mp odd).neg_one_zpow] at hm; norm_num at hm
  obtain ⟨m,e⟩ := ev
  refine ⟨m, ?_⟩
  rw [two_mul, ← e]
  -- radial argument as in ThresholdLiteral
  apply weightParam_injective
  ext z
  let r := ‖z.val‖
  have hr : 0 < r := norm_pos_iff.mpr z.ne_zero
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let u := Units.mk0 (r : ℂ) hr'
  have hu : ‖u.val‖ = r := by simp [u, abs_of_pos hr]
  have hh := kill u ⟨r,rfl⟩
  rw [weightChar, hu, show u.val = _ from Eq.refl (r : ℂ), div_self hr', one_zpow, one_mul] at hh
  rw [char_weightParam, char_weightParam, weightChar, weightChar, hh]
  simp

omit [Stabilizers K] in
theorem algebraic (hR : ∀ σ, KillsReal X σ) : X.toParam.LAlg := by
  intro σ a ha
  obtain ⟨m,rfl⟩ := shape X σ (hR σ) a ha
  exact ⟨m, by simp⟩

theorem field_exists (threshold : Threshold K) (hR : ∀ σ, KillsReal X σ) :
    ∃ E₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ E₀ ∧
      ∀ w, Good X w → ∀ z ∈ frobs K (.id ℚ) w, ∀ j : ℤ, X.char (z ^ j) ∈ E₀ := by
  classical
  let S := (X.toParam.archWeights (algebraMap ℚ ℂ)).toFinset
  let d := S.sup fun a => a.1.natAbs
  have hb : ∀ σ, ∀ a ∈ X.toParam.archWeights σ, ∃ m : ℤ, |m| ≤ d ∧ a = (2*m,0) := by
    intro σ a ha
    obtain ⟨m,rfl⟩ := shape X σ (hR σ) a ha
    rw [Subsingleton.elim σ (algebraMap ℚ ℂ)] at ha
    have le : (2*m).natAbs ≤ d := Finset.le_sup (s := S)
      (f := fun a => a.1.natAbs) (Multiset.mem_toFinset.mpr ha)
    exact ⟨m, by rw [abs_le]; omega, rfl⟩
  obtain ⟨E₀,fd,h⟩ := threshold ℚ _ _ d X.unitary_toParam hb
  refine ⟨E₀,fd,fun w hw z hz j => ?_⟩
  rw [← X.char_toParam]
  exact (h w ((good_iff ..).mp hw) z hz).1 j

omit [Stabilizers K] in
theorem kill_iff_shape (σ) :
    KillsReal X σ ↔ ∀ a ∈ X.toParam.archWeights σ, ∃ m : ℤ, a = (2*m,0) := by
  refine ⟨shape X σ, ?_⟩
  rintro h z ⟨r,hr⟩
  let Y := X.comp (polar K (.id ℚ) σ)
  have e (x) : Y.toParam.char x =
      ((X.toParam.archWeights σ).map (weightChar · x)).sum :=
    (Param.weights_eq_iff_char (archExtension σ)
      (X.toParam.locInf (.mk σ)) _).mp rfl x
  change z ∈ Y.rep.ρ.ker
  have : z ∈ Y.toParam.ker := by
    rw [Param.mem_ker_iff]
    intro x
    rw [e,e]
    refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro a ha
    obtain ⟨m,rfl⟩ := h a ha
    have hz : ((z : ℂ) / ‖(z : ℂ)‖)^2 = 1 := by
      rw [div_pow, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, hr,
        Complex.normSq_ofReal, Complex.ofReal_mul, ← hr, sq, div_self]
      exact mul_ne_zero z.ne_zero z.ne_zero
    simp [weightChar, mul_div_mul_comm, zpow_mul]
    rw [mul_pow, hz, one_mul]
  rwa [Param.ker_eq_of_iso _ _ Y.rep_toParam] at this

theorem play_param (P : Param (ZF K (.id ℚ))) (h : P.Unitary)
    (b : ∀ σ, ∀ a ∈ P.archWeights σ, ∃ m : ℤ, a = (2*m,0)) :
    ∃ X : URep (ZF K (.id ℚ)), (∀ σ, KillsReal X σ) ∧
      X.dim = P.dim ∧ X.char = P.char ∧ Good X = P.GoodAt := by
  let X := (P.ucl h).urep
  have e : X.toParam = P := P.toParam_ucl h
  exact ⟨X, fun σ => by rw [kill_iff_shape,e]; exact b σ,
    by rw [← X.dim_toParam,e], by rw [← X.char_toParam,e],
    funext fun w => propext (by rw [good_iff,e])⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
