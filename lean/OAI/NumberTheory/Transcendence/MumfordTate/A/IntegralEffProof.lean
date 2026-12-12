module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.IntegralEff
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiScheme
public import OAI.NumberTheory.Transcendence.Eff.Integral
public import OAI.NumberTheory.Transcendence.Eff.AlgebraLinearMap
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCochain

/-! # Integral Betti basis algorithms -/

namespace OAI.NumberTheory.Transcendence.Effective
open AlgebraicGeometry Module

lemma top_of_abGens :
    Can (ALL (M : Type*) [AddCommGroup M] [ERep M],
      abGens M ⟶ₑ getE (⊤ : Submodule ℤ M)) := by
  eff_intro' M +h
  eff_obtain l hl := h
  eff_use l
  · eff
  · exact AddSubgroup.toIntSubmodule.symm.injective
      ((Submodule.span_int_eq_addSubgroupClosure _).trans hl)

variable [AnSA] [FullMapAPI] [FreeAbAPI] [BettiCompute]

lemma semi_basis :
    Can (ERING R, EBASE R s, ECELL R X, INPUT i, EFIN n,
      INPUT b : Basis n ℚ (X.HB s ℚ i), semi (X.IntegralBasis s i b)) := by
  eff_intro' R s X i n b
  eff_apply Vector.semi_integralBasis
  all_goals eff (full) [top_of_abGens]

omit [AnSA] [FullMapAPI] [FreeAbAPI] [BettiCompute] in
lemma coords :
    Can (ERING R, EBASE R s, ECELL R X, INPUT i, EFIN n,
      INPUT b : Basis n ℚ (X.HB s ℚ i), ALL h : X.IntegralBasis s i b, getE (⇑h.coords)) := by
  eff_intro' R s X i n b h
  eff_change getE h.coords
  eff [Vector.can_integral_coords]

variable [Cell.HBFinite]

lemma find_basis :
    Can (ERING R, EBASE R s, ECELL R X, INPUT i,
      FIND p : Σ n : ℕ, Basis (Fin n) ℚ (X.HB s ℚ i),
      X.IntegralBasis s i p.2) := by
  eff_intro' R s X i
  eff_search
  · obtain ⟨n,b,h⟩ := X.exists_integralBasis s i
    exact ⟨⟨n,b⟩,h⟩
  · eff
  · eff [semi_basis]

public theorem IntegralEff.assemblyStep : IntegralEff where
  semiBasis := by
    eff_intro' R s
    eff_apply semi_basis R s eff_arrow eff_stop
    · eff
    · eff [AnCore.toExact]
  coords := by
    eff_intro' R s
    eff_apply OAI.NumberTheory.Transcendence.Effective.coords R s eff_arrow eff_stop
    · eff
    · eff [AnCore.toExact]
  basis := by
    eff_intro' R s
    eff_apply find_basis R s eff_arrow eff_stop
    · eff
    · eff [AnCore.toExact]

end OAI.NumberTheory.Transcendence.Effective
