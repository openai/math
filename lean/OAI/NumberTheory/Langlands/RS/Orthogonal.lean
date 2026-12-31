module

public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.HilbRepOps
public import OAI.NumberTheory.Langlands.RS.FEAPI
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.HilbRep.Intertwines.SchurIso
import OAI.Analysis.Langlands.HilbRepGram
import OAI.NumberTheory.Langlands.OpsBasic
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.RealizationBasic
import Mathlib.MeasureTheory.Function.Holder

/-!
# Orthogonality for the Rankin–Selberg period
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands

open _root_.MeasureTheory Filter MGL
open scoped ComplexConjugate InnerProductSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

private lemma dense_ne (π : UCusp F n) {x : π.rep.ASmooth} (hx : x ≠ 0) :
    DenseRange π.rep.aVal := by
  apply π.irred.dense (S := LinearMap.range π.rep.aVal.toLinearMap)
  · rintro g _ ⟨y, rfl⟩
    exact ⟨_, π.rep.aVal_aρ g y⟩
  · intro h
    have hv : π.rep.aVal x ∈ LinearMap.range π.rep.aVal.toLinearMap := ⟨x, rfl⟩
    rw [h, Submodule.mem_bot] at hv
    exact hx (π.rep.aVal_injective (hv.trans (map_zero _).symm))

private lemma toL2 (π : UCusp F n) (r : CuspRealization π.rep)
    (hd : DenseRange π.rep.aVal) :
    ∃ T : π.rep →L[ℂ] Lp ℂ 2 (autoMeasure n F), ∀ x, T (π.rep.aVal x) =ᵐ[autoMeasure n F] r.form x := by
  obtain ⟨T, hT⟩ := extend_gram π.rep.aVal (fun x => (r.memLp x).toLp _)
    (hd.mono Submodule.subset_span)
    (by
      intro x y
      rw [r.inner, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(r.memLp x).coeFn_toLp, (r.memLp y).coeFn_toLp] with g hx hy
      rw [hx, hy, RCLike.inner_apply', mul_comm])
  refine ⟨T.toContinuousLinearMap, fun x => ?_⟩
  simpa [hT] using (r.memLp x).coeFn_toLp

private lemma conjugate_of_invariant (π τ : UCusp F n)
    (dp : DenseRange π.rep.aVal) (dt : DenseRange τ.rep.aVal)
    (B : π.rep →L[ℂ] τ.rep →L[ℂ] ℂ)
    (hne : B ≠ 0)
    (hinv : ∀ g x y,
      B (π.rep.ρ g (π.rep.aVal x)) (τ.rep.ρ g (τ.rep.aVal y)) = B (π.rep.aVal x) (τ.rep.aVal y)) :
    π.base = τ.base.dual := by
  have hinv' (g) (x) (y) : B (π.rep.ρ g x) (τ.rep.ρ g y) = B x y := by
    induction x using dp.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · induction y using dt.induction_on
      · exact isClosed_eq (by fun_prop) (by fun_prop)
      · exact hinv ..
  let T : π.rep →L[ℂ] τ.rep.conj := B
  have hT : π.rep.Intertwines τ.rep.conj T := by
    intro g x
    change B (π.rep.ρ g x) = τ.rep.conj.ρ g (B x)
    ext z
    obtain ⟨y, rfl⟩ := τ.rep.ρ_surjective g z
    obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℂ τ.rep).surjective (B x)
    rw [hinv', ← hv, τ.rep.conj_ρ]
    exact (τ.unitary.inner ..).symm
  have hi := hT.isIso_of_ne_zero π.unitary τ.unitary.conj π.irred τ.irred.conj hne
  exact HilbDual.eq_of_isIso (hi.trans τ.base.rep_dual.symm)

private lemma bilinear (π τ : UCusp F n)
    (r : CuspRealization π.rep) (s : CuspRealization τ.rep)
    (dp : DenseRange π.rep.aVal) (dt : DenseRange τ.rep.aVal) :
    ∃ B : π.rep →L[ℂ] τ.rep →L[ℂ] ℂ, ∀ x y, B (π.rep.aVal x) (τ.rep.aVal y) =
      ∫ g, r.form x g * s.form y g ∂autoMeasure n F := by
  obtain ⟨T, hT⟩ := toL2 π r dp
  obtain ⟨S, hS⟩ := toL2 τ s dt
  let P := (ContinuousLinearMap.mul ℂ ℂ).lpPairing (autoMeasure n F) 2 2
  refine ⟨P.bilinearComp T S, fun x y => ?_⟩
  change P (T _) (S _) = _
  unfold P
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hT x, hS y] with g hx hy
  rw [hx, hy]
  rfl

variable [NeZero n]

/-- Nonzero equal-rank residue pairing forces contragredience
(when the two split eigencharacters cancel). -/
lemma dual_of_residuePair (π τ : UCusp F n) (r : CuspRealization π.rep) (s : CuspRealization τ.rep)
    (he : ∃ c d : ℂ, c + d = 0 ∧ (∀ x, SplitEigen c (r.form x)) ∧ ∀ y, SplitEigen d (s.form y))
    (hn : ∃ x y, residuePair .equal (r.form x) (s.form y) ≠ 0) :
    π.base = τ.base.dual := by
  obtain ⟨c, d, hcd, hr, hs⟩ := he
  have hh x y t g : r.form x (split n F t * g) * s.form y (split n F t * g) =
      r.form x g * s.form y g := by
    rw [hr, hs, mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, hcd]
    simp
  obtain ⟨x₀, y₀, hne⟩ := hn
  have hn' : ∫ g, r.form x₀ g * s.form y₀ g ∂autoMeasure n F ≠ 0 := by
    simpa only [residuePair, centered_apply, hh] using hne
  have dx := dense_ne π (show x₀ ≠ 0 by rintro rfl; simp at hn')
  have dy := dense_ne τ (show y₀ ≠ 0 by rintro rfl; simp at hn')
  obtain ⟨B, hB⟩ := bilinear π τ r s dx dy
  apply conjugate_of_invariant π τ dx dy B
  · rintro rfl
    exact hn' (hB x₀ y₀).symm
  · intro y x z
    rw [← π.rep.aVal_aρ, ← τ.rep.aVal_aρ, hB, hB]
    simp only [← r.form_mul, ← s.form_mul]
    exact (autoMeasure_right ((r.continuous x).mul (s.continuous z)).stronglyMeasurable
      (by intros; simp only [Pi.mul_apply, r.rational, s.rational]) (hh x z) y).integral_eq

omit [NeZero n] in
/-- Pairing against one's conjugate does not vanish. -/
lemma residuePair_equal_conj_ne (π : UCusp F n) (r : CuspRealization π.rep) {x : π.rep.ASmooth}
    (hx : x ≠ 0) : residuePair .equal (r.form x) (fun g => conj (r.form x g)) ≠ 0 := by
  have hn g t : ‖r.form x (split n F t * g)‖ = ‖r.form x g‖ := by
    let z := splitUnit n F t
    have h : π.rep.aρ (split n F t) x = (π.base.central z : ℂ) • x := by
      apply π.rep.aVal_injective
      rw [π.rep.aVal_aρ, map_smul]
      exact π.base.ρ_scalar z _
    rw [(split_commute t g).eq, r.form_mul, h, map_smul, Pi.smul_apply, norm_smul,
      π.base.central_unitary z, one_mul]
  have hi : residuePair .equal (r.form x) (fun g => conj (r.form x g)) =
      ⟪π.rep.aVal x, π.rep.aVal x⟫_ℂ := by
    rw [r.inner, residuePair]
    apply integral_congr_ae
    filter_upwards with g
    rw [Complex.mul_conj, mul_comm, Complex.mul_conj, centered_apply]
    simp only [Complex.normSq_eq_norm_sq, hn]
  rw [hi]
  exact fun h => hx (π.rep.aVal_injective
    ((inner_self_eq_zero.mp h).trans (map_zero _).symm))

end OAI.NumberTheory.Langlands.RS
