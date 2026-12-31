module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Recovers
public import OAI.NumberTheory.Langlands.Explicit.Uniqueness.UniquenessAPI
public import OAI.NumberTheory.Langlands.EulerData.AnalyticAPI
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.LocalBasic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData.Good.TraceUnique
import OAI.NumberTheory.Langlands.EulerData.HasSpectrum.SpectrumSum
import OAI.NumberTheory.Langlands.EulerAnalytic
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.EulerData.Algebra
import OAI.NumberTheory.Langlands.Good
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KChar
import OAI.NumberTheory.Langlands.UnitaryDualUnit

/-! Recover all Euler traces from the first ones. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

namespace Recovery

open Analysis.Langlands HeckeLFunctions

open _root_.Filter _root_.NumberField EulerData

noncomputable section

section
variable (D : EulerData ℚ) (m : ℝ → ℕ)

private def canonical : TraceData where
  b := D.explicit.coeff
  N := D.conductor
  shifts := D.shifts
  mass t := m t

private lemma datum : (canonical D m).datum = D.explicit := rfl

/-- As `EulerData.explicit_coeff_p`. -/
private lemma coeff_p (v : FinPlace ℚ) (j : ℕ+) :
    (canonical D m).b (v.p,j) = D.coeff (v,j) := by
  have e (u : FinPlace ℚ) (n) : primeBelow (u,n) = (u.p,n) :=
    Prod.ext rfl (Subtype.ext (by simp [primeBelow]; rfl))
  have h : powersOver ℚ (v.p,j) = {(v,j)} := by
    ext ⟨_,_⟩
    simp [e, FinPlace.p_injective.eq_iff]
  simp [canonical, explicit, rationalCoeffs, h]

private lemma canonical_good (hs : D.HasSpectrum m 0) (ht : D.Tempered)
    (hi : ∃ n : ℕ, D.conductor = n) :
    (canonical D m).Good D.shifts.card where
  bounded := by
    obtain ⟨n, hn⟩ := ht.growth.exists_bound_coeff
    use n
    rintro ⟨p,j⟩
    obtain ⟨v,rfl⟩ := FinPlace.bijective_p.surjective p
    rw [coeff_p]
    simpa using hn (v,j)
  integer := hi
  positive := D.conductor_pos
  card := rfl
  re := ht.shifts_nonneg
  nonneg _ := Nat.cast_nonneg _
  tempered := by
    refine ⟨2,(hs.m_summable_rpow (a := 2) (by norm_num)).congr (fun t => ?_)⟩
    rw [Real.rpow_neg (by positivity)]
    simp [canonical, div_eq_mul_inv]
  formula := by
    refine (TraceData.formula_iff_real _ ht.shifts_nonneg).mpr ?_
    intro f hf hc _
    rw [datum, D.explicit_trace hc, hs.trace f hf hc]
    simp [canonical]

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (X : URep.Class (RZ K))

open URep.Class

private lemma mult_eq (hs : X.Simple) (hm : Moving X) : X.dual.timeMult = 0 := by
  classical
  let u : UDual (RZ K) := ⟨X, hs⟩
  funext t
  change u.val.dual.timeMult t = 0
  rw [timeMult_dual, timeMult_eq, TimeMode.irred_time, mult_val u]
  apply ite_eq_right
  intro e
  obtain ⟨z, hz, hn⟩ := hm
  apply hn
  rw [Kernel.rho_one_iff]
  change u.char z = u.dim
  erw [e, UDual.dim_line, UDual.char_line]
  change timeChar (-t) z.1 = _
  rw [hz, map_one, Nat.cast_one]

variable [Stabilizers K] [FullLocal K] [FullLocalBasic K]

set_option backward.isDefEq.respectTransparency.types false in
private lemma good_coeff {v : FinPlace ℚ} (hv : X.dual.toParam.GoodAt v)
    {f : RZ K} (hf : f ∈ frobs K (.id ℚ) v) :
    X.dual.euler.coeff (v,1) = X.char f := by
  rw [euler, EulerData.coeff, Param.fullEuler_roots, ((Param.unramified_locFin _ _).mpr hv).eulerRoots_frob,
    ← hv.roots_inv_eq_locFin _ hf]
  simp [char_dual]

theorem recover [PrimeDistribution K] [Explicit.Uniqueness] [HasSpectra K] [EulerBounds K]
    (analytic : SpectralAnalyticTheorem) (hs : X.Simple) (hm : Moving X)
    (hi : ∃ n : ℕ, X.dual.euler.conductor = n) :
    ∃ D, Recovers X D := by
  obtain ⟨m,hsp⟩ := HasSpectra.spectrum X.dual
  rw [mult_eq X hs hm] at hsp
  have ht := EulerBounds.tempered X.dual
  have law := analytic ht hsp
  let D := canonical X.dual.euler m
  have good : D.Good X.dim := by
    have hc := canonical_good _ _ hsp ht hi
    rw [EulerBounds.shifts_card, Module.finrank_self, one_mul, dim_dual] at hc
    exact hc
  have eq v hv f hf : D.b (FinPlace.p v,1) = X.char f :=
    (coeff_p _ _ v 1).trans (good_coeff X hv hf)
  have ev := X.dual.toParam.eventually_goodAt.mono eq
  refine ⟨D, good, ev, ?_, eq, coeff_p X.dual.euler m, rfl, rfl, ?_⟩
  · intro D' h' s hs agrees
    refine h'.unique good ?_ s hs ?_
    · obtain ⟨ε,hε⟩ := law.fe
      exact law.continuation.explicit_isAnalytic hε
    · have ev' : ∀ᶠ v : FinPlace ℚ in cofinite, v.p ∉ s → D'.b (v.p,1) = D.b (v.p,1) := by
        filter_upwards [ev, agrees] with v h h' hp
        obtain ⟨f,hf,e⟩ := h' hp
        exact e.trans (h f hf).symm
      simpa using FinPlace.ratEquiv.symm.injective.tendsto_cofinite.eventually ev'
  · intro s
    rw [law.ord_centered]
    simp [signedSpectrum, D, canonical]

end
end Recovery
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
