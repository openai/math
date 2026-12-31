module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.SamplingAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.BoardExperiment
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler.LensExperiment
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SamplerBuild
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.SignProof

/-!
# Sampling theorem

Unconditional proof of the sampling API.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

theorem SamplingAPI.proved : SamplingAPI := by
  refine ⟨fun {K S F} h => Furnace.sampling ?_⟩
  intro A P δ v
  obtain ⟨σ⟩ := Furnace.exists_sampler v
  refine ⟨{
    Ω := σ.Sample
    p := σ.p
    draw := σ.draw h
    ε := σ.allowance
    nonneg := σ.allowance_nonneg
    bill := σ.budget
    ok := ?_
    mem := σ.mem
    shift g hg := ⟨_,fun _ _ => rfl, σ.shift g hg⟩
    board := σ.board h
    lens _ _ t := σ.lens h t
  }⟩
  intro w s m _ e
  refine {
    active := σ.active h w
    mass := σ.mass w
    mem := m
    partition := σ.partition w
    level := ?_
    fuel := (σ.fuel h w).trans (EReal.coe_le_coe_iff.mpr e)
    range := (Furnace.signing.range v.radius _).mpr ⟨_, σ.range h w, rfl⟩
    support := s
  }
  intro i
  obtain ⟨t,ht,hx⟩ := σ.level i (w i).1 (w i).2
  exact ⟨t,ht,(σ.proj h w i).trans hx⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
