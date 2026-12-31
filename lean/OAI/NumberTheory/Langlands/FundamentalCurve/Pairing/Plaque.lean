module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Engraves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Gamma
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs.Single

/-! # Unary chart identification -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}

open Filter Topology

/-- A local identification of harmonic legs. -/
structure Plaque {B} (F : Panel K (K.ord n) B) (m : Metering K) (d : Deco B)
    (seen : d.O → Prop) (g : K.V n →ₗ[ℂ] d.O) : Prop where
  engraves (v) : F.Engraves m v (g v)
  injective : Function.Injective g
  covers {x} : seen x → x ∈ Set.range g
  small (v : ℕ → K.V n) :
    d.Small (fun i => g (v i)) ↔ Tendsto v atTop (𝓝 0)

variable {m : Metering K} {d : Deco K.unaryChart}

theorem Marking.RecoversBy.engraves {g} (h : (m.marking _).RecoversBy d g) (v) :
    (K.full (K.ord 1)).Engraves m v (g (v 0)) := by
  obtain ⟨a,ha⟩ := h.witness (v 0)
  obtain ⟨I,hI⟩ := ha.written
  let u j : K.leg (K.ord 1) 0 := ⟨a j, K.mem_leg_unary ..⟩
  refine ⟨a, ⟨fun j => K.single _ 0 (u j), fun j => ?_, ?_⟩,
    ⟨I,fun _ f g w j => hI j f g w⟩, h.realize a ha⟩
  · change Phi.map (𝟙 _) (K.total _ _) = _
    rw [Phi.map_id, K.total_single]
  · simp only [Marking.point_single]
    rw [← Legs.single_one ℝ v, Marking.vector_single]
    exact ((Legs.single ℝ (0 : Fin 1)).continuous.tendsto _).comp ha.tendsto

theorem Marking.RecoversBy.plaque {g} (h : (m.marking _).RecoversBy d g)
    {seen} (hs : ∀ x, seen x → K.Fixed d x) :
    Plaque (K.full (K.ord 1)) m d seen (g.comp (Legs.proj ℂ 0).toLinearMap) where
  engraves := h.engraves
  injective := h.injective.comp (Legs.once ℂ).symm.injective
  covers {x} hx := by
    obtain ⟨v,rfl⟩ := h.lift (hs _ hx)
    exact ⟨Legs.once ℂ v, congrArg g (Legs.once_apply ℂ v 0)⟩
  small v := by
    let e : K.V 1 ≃ₗᵢ[ℂ] K.H := (Legs.once ℂ).symm
    refine (h.small (fun i => e (v i))).trans ?_
    rw [e.isometry.isEmbedding.isInducing.tendsto_nhds_iff (f := v), map_zero]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
