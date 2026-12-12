module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Integration
public import OAI.NumberTheory.Transcendence.Geo.SA.EffNash
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDet
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffRing

/-! # Effective integration on overconvergent simplices -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local irreducible] Geo.toForm

open Betti Analytic MeasureTheory NForms Simplicial
open scoped BettiEff

@[effect] lemma esa.timeVector [ESABase] :
    Can (INPUT n : ℕ, INPUT i : Fin n, esaC (timeVector i)) := by
  unfold Betti.timeVector
  esa_eff

local macro "EINT " K:ident ppSpace X:ident ppSpace σ:ident ppSpace n:ident ", " t:term : term =>
  `(ERING $K, ESCH $K $X, ALL $σ:ident : $K →+* ℂ,
    baseExact (Sp.pt $σ) ⟶ₑ INPUT $n:ident : ℕ, $t)

variable [AnSA]

@[effect] lemma esa.integrandWord_eff :
    Can (EINT K X σ n, SAINPUT F : (Fin n → ℝ) → X.pt (Sp.pt σ),
      INPUT a b, esa (integrandWord σ F a b)) := by
  unfold NForms.integrandWord
  esa_eff

variable [SubAPI] [RegAPI]

@[effect] lemma esa.integrand_eff :
    Can (EINT K X σ n, SAINPUT F : (Fin n → ℝ) → X.pt (Sp.pt σ),
      INPUT l, esa (integrand σ F l)) := by
  unfold NForms.integrand
  esa_eff

lemma kz.integrate_asForm [AffineAPI] :
    Can (EINT K X σ n, ALL [IsAffine X.X],
      INPUT (s : C(simplex n,X.pt (Sp.pt σ))) (a : (cx X).E n),
      ALL h : NashSimplex ∅ s, kz (Form.integrate
        (⟨s,h.smooth⟩ : (smoothSing (X.pt (Sp.pt σ))) _⦋n⦌) (asForm σ a))) := by
  eff_intro' K X σ n s (a,ha) h
  eff_obtain l el := ha
  obtain ⟨hl,e⟩ := el
  obtain rfl := ((mk_eq_iff X l hl a).mpr e).symm
  eff_obtain f hf := find_nashExt K X (Sp.pt σ) n s h
  all_goals try eff
  obtain ⟨hd,he⟩ := hf.viaBary_spec
  rw [integrate_asForm_mk σ (viaBary f) l hl _ hd he]
  eff_apply kz.set n _ _ (integrableOn_integrand σ (viaBary f) l hl hd)
  all_goals esa_eff

end OAI.NumberTheory.Transcendence.Effective
