module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Class
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.Groups.RSys.Rep
import OAI.NumberTheory.Transcendence.Groups.Separation.Tests
import OAI.NumberTheory.Transcendence.MumfordTate.F.Projected
import OAI.NumberTheory.Transcendence.MumfordTate.F.Refine

/-!
# Frobenius classes

Apply trace agreement to each of finitely many tests for semisimple
conjugacy. This yields pairwise matching in the whole group. Then
invoke cyclic components to refine the matching, and conclude on
rational orbits.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Groups RSys Matrix Set Filter Arith.Local

variable {geo : GeoPred} {t : Sys ⊥ Unit} {φ : Phi}
  {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
  {X : Sys K n}

private theorem test_pair (hi : G.Inputs geo t φ) (hx : geo K X)
    (u : ClassTest ℚ X.group) :
    ∀ᶠ p in cofinite, ∀ ι, Fixes (φ.over K p ι) K →
      ∀ ℓ, ℓ ≠ p → ∀ σ, IsGeoFrobK K ι σ →
        ∀ τ (hz : twist τ (X.crBetti φ p ι) ∈ X.group),
          u.value ⟨_, X.rho_mem_group ℓ σ⟩ = u.value ⟨_, hz⟩ := by
  obtain ⟨Y, hy, he⟩ := X.exists_rep u.regular u.rational
  have hC : Y.IsHom Y u.C := by
    refine (hy.isHom_iff hy).mpr ⟨u.coeff, fun g => ?_⟩
    have h := u.bimodule g
    rw [← he] at h
    exact h.eq.symm
  have ht : Y.TraceAgreement φ :=
    hi.traceAgreement Y ((hi.tens K).generatedBy hx hy)
  filter_upwards [ht.trace_crBetti hC] with p hp ι hf ℓ hℓ σ hσ τ hz
  obtain ⟨r, hc, hr⟩ := hp ι
  rw [← u.rational_value τ (.rat τ) _ (X.crBetti_mem_group _ _ _ hf)]
  unfold ClassTest.value
  rw [← he, hy.rep_rho, hy.rep_crBetti hf, hc, hr ℓ hℓ σ hσ]
  exact (map_ratCast τ _).symm

private theorem coarse [Chevalley] [StructureTheory]
    (hi : G.Inputs geo t φ) (hx : geo K X) :
    ∀ᶠ p in cofinite, Paired X φ X.group p := by
  obtain ⟨d, u, hu⟩ := X.zClosed_group.exists_class_tests X.definedOver_group
  filter_upwards [hi.valid K, eventually_all.mpr (fun i => test_pair hi hx (u i))]
    with p hf hp ι ℓ hℓ σ hσ
  have hm := X.rho_mem_group ℓ σ
  constructor
  · exact X.zClosed_group.theory.orbit_closed (X.zClosed_group.theory.ssPart_mem hm)
      (isSS_ssPart _)
  intro τ
  have hz := X.definedOver_group τ (.rat τ) (X.crBetti_mem_group _ _ _ (hf ι))
  exact (hu ⟨_, hm⟩ ⟨_, hz⟩).mp (fun i => hp i ι (hf ι) ℓ hℓ σ hσ τ hz)

public theorem ClassTheorem.assemblyStep [Chevalley] [StructureTheory] :
    ClassTheorem := by
  intro geo t φ hi hc K _ n _ _ X hx
  exact paired_classes hi.valid (hc X hx) (coarse hi hx)
    (refine_paired (hc X hx)
      (fun _ _ h => hc _ (hi.base hx h))
      (fun _ _ h => coarse hi (hi.base hx h)))

end OAI.NumberTheory.Transcendence.MumfordTate.F
