module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Arithmetic
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Artin
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodDlog
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Artin
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Empty

/-! # Arithmetic data and factorization of gauges over ℚ -/

@[expose] public section
noncomputable section

open AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate
open Groups Cell MumfordTate


variable [Geo.Comparison] [EmptyNatural]

omit [EmptyNatural] in
lemma gm_dual [GmPeriodDlog] {k : Type} [Field k]
    (s : k →+* ℂ) (K : IntermediateField ℚ ℂ) :
    ((Gm.frames s).aSys K).dual = aTate s K := by
  refine RSys.ext ?_ ?_
  · ext i j
    rw [RSys.dual_P, glDual_val, Matrix.transpose_apply,
      Frames.aSys_P, Gm.frames_period_inv]
    cases i; cases j; rfl
  · change ((single (Gm k)).gsys s 1 (Gm.frames s).b).dual.T =
      (GSys.lefschetz s).dual.T
    rw [GSys.gsys_Gm]

theorem ArithmeticData.assemblyStep [GmPeriodDlog] : ArithmeticData where
  jump hs _ _ _ _ _ r _ hσ := (EmptyNatural.natural _).jump hs hσ r
  along ht _ hu _ _ f _ _ _ _ _ _ _ a b :=
    let h := (EmptyNatural.natural _).along ht f hu a b
    ⟨h.rat, h.rat_dR, (Gauge.res_gsys hu f _ a.b b.b).comm⟩
  tate := ⟨_, gm_dual ..⟩

section artin

variable (k : Type) [Field k] [NumberField k] [DecidableEq (k →+* ℂ)]
local notation "s₀" => Sp.pt ratInC

omit [EmptyNatural] in
lemma castBasis_artin :
    (artin k).castBasis s₀ 0 ℚ ℂ (artinBBasis k s₀ ℚ) =
      artinBBasis k s₀ ℂ := by
  refine DFunLike.ext _ _ (fun j => ?_)
  apply (artinB k s₀ ℂ).injective
  funext t
  apply (unitB (Sp.pt t) ℂ).injective
  rw [artinB_artinBBasis, ← pullB_artinPt,
    castBasis_apply, castB_apply, ← Along.postS_pullB, pullB_artinPt, artinB_artinBBasis]
  split
  · have h := toBC_oneC t
    rw [oneC, toBC_tmul, one_smul, castB_apply] at h
    exact h
  · simp

lemma jumpArtin (σ : GalC) (x) (t : k →+* ℂ) :
    (jumpGauge ratInC σ).artinAct k x (σ.toRingHom.comp t) = x t := by
  obtain ⟨x,rfl⟩ := (artinB k s₀ ℂ).surjective x
  rw [← Gauge.artinB_act]
  let b := artinBBasis k s₀ ℂ
  have repr y i : b.repr y i = artinB k s₀ ℂ y i := by
    simp [b,artinBBasis]
  rw [← repr, ← repr, ← LinearMap.toMatrix_mulVec_repr b]
  have h := (jumpGauge ratInC σ).matrix_actB (artinBBasis k s₀ ℚ)
  rw [castBasis_artin, ← Gauge.val_gl] at h
  rw [h, Matrix.mulVec, dotProduct]
  have e (j) :
      ((jumpGauge ratInC σ).gl (artin k) 0 (artinBBasis k s₀ ℚ)).val
        (σ.toRingHom.comp t) j = if t = j then 1 else 0 :=
    (EmptyNatural.natural ⊥).jumpGauge_artin k ratInC σ t j
  simp_rw [e]
  simp

end artin

theorem ArithmeticFactor.assemblyStep [Spread.BasicFacts.{0}] [ForgetToQ] :
    ArithmeticFactor where
  factor g := by
    classical
    obtain ⟨σ,hσ⟩ := g.exists_gal_actEmb
    let h := jumpGauge ratInC σ.symm
    have hx : Gauge.FixesArtin (h⁻¹*g) := by
      apply Gauge.fixesArtin_of_inv_mul
      intro k _ _ x
      funext t
      conv_rhs => rw [g.artinAct_apply, hσ]
      have hh := jumpArtin k σ.symm x (σ.toRingHom.comp t)
      rwa [show σ.symm.toRingHom.comp (σ.toRingHom.comp t) = t by ext; simp] at hh
    obtain ⟨a,ha⟩ := hx.lift qbarMap
    exact ⟨σ.symm,a,(eq_inv_mul_iff_mul_eq.mp ha).symm⟩

end OAI.NumberTheory.Transcendence.MixedTate
