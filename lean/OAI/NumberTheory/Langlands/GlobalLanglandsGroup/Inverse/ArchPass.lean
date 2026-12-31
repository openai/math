module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Packet
public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
public import OAI.NumberTheory.Langlands.ArchRS.Independent
public import OAI.NumberTheory.Langlands.Arch.DecayIntegral.Integral
public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
public import OAI.NumberTheory.Langlands.ArchGL.Decay.DecayAPI
public import OAI.NumberTheory.Langlands.RS.ArchPadTheory.ArchPadAPI
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.Arch.Decay.DecayLemmas
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.TensorFourier
import OAI.NumberTheory.Langlands.Mellin

/-!
# Passing the archimedean tests
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open Langlands RepresentationTheory.Langlands

open _root_.MeasureTheory Langlands.Arch Langlands.MGL Langlands.RS
open scoped SchwartzMap

variable {n : ℕ}

section Local
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {p q : HilbRep (MGL n K)} {W W' : MGL n K → ℂ}

private lemma single [PrincipalWh] {ψ : AddCharacter K} {χ}
    (hp : (principal χ).SmoothTo p) (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ p) :
    ∃ T ∈ wh ψ p, ∃ v, W = coeff T v := by
  by_cases h : wh ψ p = ⊥
  · rw [whittaker_eq_bot_iff.mpr h, Submodule.mem_bot] at hw
    exact ⟨0, Submodule.zero_mem _, 0, hw.trans (coeff_zero _).symm⟩
  obtain ⟨T, ht, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨T, ht, ((((PrincipalWh.unique χ).transfer hp).mem_iff hψ ht hn).mp hw)⟩

variable [MeasurableSpace K] [BorelSpace K]

omit [IsArch K] in
private lemma cover {Φ b} (hb : b < (1 : ℝ) / 2)
    (hi : ∀ s : ℂ, b < s.re → Integrable (bFn .equal W W' Φ s) (unipLocalQ n K))
    {I} (h : IsIntegral .equal (unipLocalQ n K) W W' Φ I) :
    Covers (unipLocalQ n K) W W' Φ (Set.Ici (1 / 2)) I := by
  intro z hz
  exact ⟨hi z (hb.trans_le hz), h.agrees hi (hb.trans_le hz)⟩

variable [DecayIntegral]

attribute [local instance low] archAlgebra

private lemma integ {b : ℝ} (hb : 0 ≤ b) (hw : Decay 0 W) (hw' : Decay b W')
    (hc : Continuous W) (hc' : Continuous W')
    (φ : 𝓢(Fin n → K, ℂ)) (s : ℂ) (hs : b < s.re) :
    Integrable (bFn .equal W W' φ s) (unipLocalQ n K) :=
  DecayIntegral.integrable .equal le_rfl hb hw hw' φ (by rwa [zero_add])
    ((((hc.mul hc').mul (φ.continuous.comp continuous_lastRow)).mul
      (continuous_nu s)).measurable)

private lemma overlap [PrincipalWh] [ArchRS.OverlapFE] {χ τ} {b : ℝ}
    (hp : (principal χ).SmoothTo p) (hq : (principal τ).SmoothTo q)
    (hd : WhDecay 0 p) (hd' : WhDecay b q) (hb : 0 ≤ b) (hb' : b < 1 / 2)
    (hw : W ∈ Whittaker (stdCharacter K) p) (hw' : W' ∈ Whittaker (stdCharacter K)⁻¹ q)
    {Φ Φ' : (Fin n → K) → ℂ}
    (hf : IsLocalSB Φ) (hf' : IsLocalSB Φ') (e : Φ' = (stdCharacter K).fourierVec Φ) :
    ∃ I I', PairLaw (unipLocalQ n K) W W' Φ Φ' False (ArchRS.factor χ τ) I I' := by
  have hs := stdCharacter_ne_one K
  have hs' := inv_ne_one.mpr hs
  obtain ⟨T, ht, v, rfl⟩ := single hp hs hw
  obtain ⟨T', ht', v', rfl⟩ := single hq hs' hw'
  have dw v := hd _ hs _ (coeff_mem ht v)
  have dw' v' := hd' _ hs' _ (coeff_mem ht' v')
  have cw v : Continuous (coeff T v) := T.continuous.comp (p.continuous_sρ v)
  have cw' v' : Continuous (coeff T' v') := T'.continuous.comp (q.continuous_sρ v')
  have hi v v' := integ hb (dw v) (dw' v') (cw v) (cw' v')
  have ct : Continuous (fun g ↦ long n K * contragredient g) :=
    continuous_const.mul continuous_contragredient
  have hi' v v' := integ hb (dw v).tilde (dw' v').tilde ((cw v).comp ct) ((cw' v').comp ct)
  have : FiniteDimensional ℝ (Fin n → K) := .of_locallyCompactSpace ℝ
  obtain ⟨φ, rfl⟩ := isLocalSB_iff_of_real.mp hf
  obtain ⟨φ', rfl⟩ := isLocalSB_iff_of_real.mp hf'
  refine exists_pairLaw ?_ (cover hb' (hi v v' φ)) (cover hb' (hi' v v' φ')) (by simp)
  rw [e]
  exact ArchRS.OverlapFE.hasFE .equal hp hq ht ht' b hb'
    (fun x y f s hs ↦ ⟨hi x y f s hs, hi' x y f s hs⟩) v v' φ

end Local

private lemma max_lt_half {ι : Type} [Fintype ι] {f : ι → ℝ}
    (h : ∀ i, |f i| < 1 / 2) :
    ∃ b, 0 ≤ b ∧ b < 1 / 2 ∧ ∀ i, |f i| ≤ b := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, by norm_num, by simp⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |f i|) Finset.univ_nonempty
  exact ⟨_, abs_nonneg (f i), h i, fun j ↦ hi j (Finset.mem_univ _)⟩

open _root_.NumberField

theorem archAnalysis {F : Type} [Field F] [NumberField F] [DecayIntegral]
    [PrincipalWh] [PrincipalDense] [ArchRS.OverlapFE] [ArchGL.Decay]
    (ha : ∀ v : InfinitePlace F, ArchPadTheory v.toPlace.Comp) : ArchAnalysis F n := by
  intro S π ψ W w u σ D h p q t r v
  have := ha v
  obtain ⟨χ, hd, he⟩ := ArchPadTheory.pad D.D.s (fun i ↦ (D.D.τ i).loc v) (fun i ↦ D.D.b i)
  have e := he (π v)
  have e' : _ = shiftGamma π D v :=
    e.trans (Finset.prod_congr rfl (fun i _ ↦ by rw [pairGamma_arch]))
  obtain ⟨b, hb, hb', hb''⟩ := max_lt_half t.shift
  have dw : WhDecay 0 (π v).rep :=
    ArchGL.Decay.tempered ((π v).tempered_arch.mp (h.tempered v))
  have du : WhDecay b (D.D.ind v) :=
    ArchGL.Decay.shifted _ _ _
      (fun i ↦ ((D.D.τ i).loc v).tempered_arch.mp (t.tempered i v)) hb hb''
  refine ⟨((∏ i, χ i) (-1) : ℂ) ^ (n - 1), ?_, ?_⟩
  · have hh : ‖((∏ i, χ i) (-1) : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← norm_pow,
        ← Units.val_pow_eq_pow_val, ← map_pow]
      simp
    rw [norm_pow, hh, one_pow]
  rw [← e']
  apply overlap (ArchRS.smoothTo_rawData _) hd dw du hb hb' _ _
    (r.sb.isLocalSB _) ((r.sb.fourier p.input.global).isLocalSB _)
  · rw [p.std]
  · rw [← p.std]
    exact p.infinite v
  · rw [← p.std, ← AddCharacter.inv_loc]
    exact q.infinite v

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
