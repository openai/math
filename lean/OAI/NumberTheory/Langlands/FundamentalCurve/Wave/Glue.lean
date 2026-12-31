module

public import OAI.NumberTheory.Langlands.WaveTower
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push.PushBasic
import OAI.NumberTheory.Langlands.WaveLieBasic
import OAI.NumberTheory.Langlands.TimeGroup.LiftMeasure
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.LambdaLemmas
import OAI.NumberTheory.Langlands.UDual.DualDescent

/-! Gluing wave data. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Function _root_.MeasureTheory TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    [V : ∀ q : LieQuotient K, Wave q.G]

theorem exists_glues (hf : ∀ q : LieQuotient K, FiniteOffOne (omega q.G))
    (ht : ∀ {q r : LieQuotient K} (e : q ≤ r), Push (LieQuotient.projOfLE e)) :
    ∃ w, Glues V w := by
  obtain ⟨μ, hμ, hm⟩ := exists_measure_lift _ hf fun e => (ht e).omega_eq
  obtain ⟨D, hD⟩ := extend_from_levels (fun q : LieQuotient K => map q.proj)
    (fun e => map (LieQuotient.projOfLE e))
    (fun e _ => Prod.ext rfl (LieQuotient.projOfLE_proj e _))
    (fun q => map_surjective q.proj_surjective)
    (fun _ => CylTest) (fun q => L q.G) (fun e _ => (ht e).dist_eq)
  obtain ⟨F, hF⟩ := extend_from_levels (fun q : LieQuotient K => q.proj)
    (fun e => LieQuotient.projOfLE e) (fun e => LieQuotient.projOfLE_proj e)
    (fun q => q.proj_surjective)
    (fun q f => ∃ σ : UDual q.G, f = σ.char) (fun _ => freqRaw) (by
      rintro q r e _ ⟨σ, rfl⟩
      have hs := LieQuotient.projOfLE_surjective e
      rw [← show (σ.comp _ hs).char = σ.char ∘ _ from funext (σ.char_comp _ hs)]
      exact (ht e).freq_comp hs σ)
  let w : Wave K := ⟨D, μ, F⟩
  refine ⟨w, ⟨fun q => ⟨fun hf => hD _ _ hf, hm q, ?_, ?_⟩, hμ⟩⟩
  · rw [← lambda_mapOffOne, show omega K = μ from rfl, hm]
  · intro ρ σ h
    change F ρ.char = _
    rw [show ρ.char = σ.char ∘ q.proj from funext h]
    exact hF _ _ ⟨σ, rfl⟩

/-- Uniqueness: the data agree (on significant values). -/
theorem Glues.unique [SecondCountableTopology K] {v w : Wave K}
    (hv : Glues V v) (hw : Glues V w) :
    @omega K _ _ _ v = @omega K _ _ _ w ∧
    (∀ f, CylTest f → @L K _ _ _ v f = @L K _ _ _ w f) ∧
    (∀ ρ : UDual K, @freq K _ _ _ v ρ = @freq K _ _ _ w ρ) := by
  refine ⟨measure_ext_proj hv.finite hw.finite.zero (fun q =>
      (@Push.omega_eq _ _ _ _ _ _ _ _ _ v _ (hv.push q)).trans (hw.push q).omega_eq.symm),
    fun f hf => ?_, fun ρ => ?_⟩
  · obtain ⟨q, g, hg, rfl⟩ := hf.eventually.exists
    have hg' := cylTest_iff.mpr hg
    exact (@Push.dist_eq _ _ _ _ _ _ _ _ _ v _ (hv.push q) _ hg').trans ((hw.push q).dist_eq hg').symm
  · obtain ⟨q, σ, rfl⟩ := ρ.eventually_comp_proj.exists
    exact (@Push.freq_eq _ _ _ _ _ _ _ _ _ v _ (hv.push q) _ σ (σ.char_comp _ _)).trans ((hw.push q).freq_comp _ σ).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
