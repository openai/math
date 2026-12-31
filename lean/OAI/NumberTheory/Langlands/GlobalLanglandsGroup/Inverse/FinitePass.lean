module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Packet
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.Finite
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse.FiniteModels
import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
import OAI.NumberTheory.Langlands.HaarProduct
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.ConductorBasic
import OAI.NumberTheory.Langlands.TensorFourier

/-!
# Passing the finite local tests
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse

open RepresentationTheory.Langlands

open BZ FiniteRS Filter

variable {F : Type} [Field F] [NumberField F] {n : ℕ} [NeZero n]
  {S : Finset (FinPlace F)} {π : AutoFamily F n} {ψ : AddCharacter (Adele F)}
  {W : MGL n (Adele F) → ℂ} {w u : Pieces F n}
  {σ : HilbDual (MGL n (Adele F))} {D : CuspSupport σ}
  [GK.Theory] [AllClassification] [HasNonarchAdmissibility]

omit [GK.Theory] [AllClassification] [NeZero n] in
private lemma in_model (h : ModelFinite π ψ w) (v : FinPlace F) :
    w v ∈ Whittaker (ψ.loc v) (π v).toIrr.rep := by
  rw [wh_rep]
  exact h.mem v

private def sign (σ : HilbDual (MGL n (Adele F))) (v : FinPlace F) : ℂ :=
  ↑((σ.loc v).toIrr.central (-1) ^ (n - 1))

omit [GK.Theory] [AllClassification] [NeZero n] [HasNonarchAdmissibility] in
private lemma sign_norm (v : FinPlace F) : ‖sign σ v‖ = 1 := by
  have e : sign σ v * sign σ v = 1 := by
    unfold sign
    rw [← Units.val_mul, ← mul_pow, ← map_mul]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sq, ← norm_mul, e]; simp)

private lemma pass [Theory] (h : Test S π) (p : Packet π ψ W w) (q : Partner D ψ⁻¹ u)
    (t : Tame D) (r : WaveRow n S) (v : FinPlace F) :
    Compatible π D ψ w u r v (sign σ v) := by
  have hψ : ψ.loc v ≠ 1 := (p.std v).symm ▸ stdCharacter_ne_one _
  have e : (signedGamma (ψ.loc v) (π v).toIrr (σ.loc v).toIrr : Mer) =
      Mer.const (sign σ v) * (shiftGamma π D v : Mer) := by
    rw [p.std, signedGamma, map_mul, MerUnits.val_const,
      ← RS.pairGamma_nonarch, gamma_finite _ D _ (stdCharacter_ne_one _)]
    rfl
  have hw := in_model p.finite v
  have hu := in_model q.finite v
  rw [AddCharacter.inv_loc] at hu
  refine ⟨sign_norm v, ?_⟩
  rw [← e]
  refine finite_pairLaw rfl rfl hψ (isMeasure_unipLocalQ ..)
    ((π v).tempered_nonarch.mp (h.tempered v)) (t.bound v)
    hw hu (dual_mem hw) ?_ (r.sb.isLocalSB _)
    ((r.sb.fourier p.input.global).isLocalSB _) rfl ?_
  · simpa only [inv_inv] using! dual_mem hu
  · exact fun hv ↦ ⟨h.inside v hv, (r.vanishes v hv).self_of_nhds⟩

omit [GK.Theory] [AllClassification] [HasNonarchAdmissibility] in
private lemma nonzero {α : Type} [One α] {f : α → ℂ} (h : f 1 = 1) : f ≠ 0 := by
  intro e
  rw [e] at h
  exact zero_ne_one h

theorem finiteAnalysis [Theory] [PairTheory] [Satake.Classify] [Satake.Unramified] :
    FiniteAnalysis F n := by
  intro S π ψ W w u σ D h p q t r
  refine ⟨sign σ, pass h p q t r, ?_⟩
  filter_upwards [p.input.global.eventually_conductor_eq_zero, p.finite.good, q.finite.good,
    Place.eventually_iff_finite.mp (eventually_stdCharacter_haar F),
    Place.eventually_iff_finite.mp r.sb.standard] with v hc hw hu hv hr
  have hψ : ψ.loc v ≠ 1 := (p.std v).symm ▸ stdCharacter_ne_one _
  have he := in_model q.finite v
  rw [AddCharacter.inv_loc] at he
  obtain ⟨sw, ew⟩ := spherical_mem (in_model p.finite v) hψ hc (nonzero hw.1) hw.2
  obtain ⟨su, eu⟩ := spherical_mem he (inv_ne_one.mpr hψ)
    (by rwa [AddCharacter.conductor_inv]) (nonzero hu.1) hu.2
  constructor
  · rw [sign, minus_one su]
    simp
  have hz := Satake.Unramified.isIntegral (NeZero.pos n) .equal ew eu hv (fun _ ↦ hr)
  rw [hw.1, hu.1, one_mul, one_smul, ← PairSpherical.roots₂ sw su, factor_finite π D t] at hz
  filter_upwards [hz] with z hz
  exact hz.2.2.symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Inverse
