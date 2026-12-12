module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.PermutationSpan
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage
open Presentation Circuit Equiv Curves Filter CAT

variable {ι : Type} {w : ThermalScale ι}
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {F : Cover L}
variable {A : StateSpace} {X : Type} [Alphabet X]

def MarkedPair.test (P : Pattern w) (x y : A X) (B τ ω : ℝ)
    (b : Bool) (m : Mask (P.block X)) : Prop :=
  ∃ e : Circle → Perm X, (∀ z ∈ m.good, m.perm z = P.embedEquiv (e z)) ∧
    m.Success x (if b then y else x) (fun z => run (e z) x)
      (B * √(Real.log P.k)) (τ * √(Real.log P.k)) ω

structure MarkedPair (P : Pattern w) (H : ℝ) (a b : ℂ) (p q : EndpointFamily F (P.block X))
    (x y : A X) (B τ ω : ℝ) : Prop
    extends Ports H a b p q (MarkedPair.test P x y B τ ω) where
  start : ∀ᶠ i in w.U, Set.range (p i).mark ⊆ Set.range (P.liftPerm X i)
  stop  : ∀ᶠ i in w.U, Set.range (q i).mark ⊆ Set.range (P.liftPerm X i)

namespace imageBand

variable {Z : Type} [DecidableEq Z] {G : Type*} [Group G]
  {ρ : G →* Perm Z} {p q : Meromorphic.Point F Z}

lemma aer_le (hp : Set.range p.mark ⊆ Set.range ρ) (hq : Set.range q.mark ⊆ Set.range ρ) :
    Meromorphic.Band p q ≤ imageBand ρ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨g, hg⟩ := hp ⟨s, rfl⟩
  obtain ⟨h, hh⟩ := hq ⟨t, rfl⟩
  exact ⟨h * g⁻¹, by simp only [map_mul, map_inv, hg, hh]⟩

lemma exactTransport [Fintype Z] (sheetTransport : Meromorphic.TransportEstimates.{0}) (hF : 0 < F.deg)
    (hp : Set.range p.mark ⊆ Set.range ρ) (hq : Set.range q.mark ⊆ Set.range ρ)
    (d : ℕ) :
    InBand (imageBand ρ) (Meromorphic.exactTransport p q d) :=
  fun i j => aer_le hp hq ((sheetTransport.laws hF).exactTransport_band p q d i j)

end imageBand

namespace MarkedPair

variable {P : Pattern w} {H : ℝ} {a b : ℂ} {p q : EndpointFamily F (P.block X)}
  {x y : A X} {B τ ω : ℝ}

lemma bandOK (wf : MarkedPair P H a b p q x y B τ ω) :
    BandOK p q (fun i => imageBand (P.liftPerm X i)) := by
  filter_upwards [wf.start, wf.stop] with i hp hq
  exact ⟨imageBand.one _, imageBand.aer_le hp hp, imageBand.aer_le hp hq⟩

end MarkedPair

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
