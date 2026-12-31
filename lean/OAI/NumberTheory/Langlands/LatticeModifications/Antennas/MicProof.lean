module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Angle
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Current provisioning -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open PIT Probe Emission Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
variable {F : Face} {m n : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

variable [DayLaw] [CanvasLaw] [CastLaw]
variable {p : x.Buttons} {t : ℕ → ℕ}
variable (h : x.Grown U p t F m)
include h

lemma powered (w : ∀ {z}, z ∈ F.cone.tube → Cord (value x U F m z) (pos x U F m)) :
    Powered x U F m := by
  let p := h.choose_spec.prod
  refine ⟨?_,w,p.toStocked.cast,fun g => p.valid.look_draws .direct g,
    fun a e _ => radiant _ _ a p.valid e⟩
  exact fun k => (p.valid.ready.seated .direct k).direct (by trivial)

lemma current [Shuttle.TicketLaw] [Forge.DialLaw]
    (w : ∀ {z}, z ∈ F.cone.tube → Cord (value x U F m z) (pos x U F m)) :
    Current x U F m t := by
  refine ⟨powered h w, quiet h.choose_spec.gift, ?_⟩
  intro σ _ L l
  let : Encodable σ := Encodable.ofCountable _
  exact ⟨_,(h.choose_spec.beacon l).calibrated⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
