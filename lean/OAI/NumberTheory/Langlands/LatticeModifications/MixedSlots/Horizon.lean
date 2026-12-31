module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab.Recovery

/-!
# Width scheduling in mixed pressure
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

/-- For mixed experiments too it suffices to have the duration ratio
at a prescribed width bounded away from zero. -/
theorem widen {I : Type} {U : UFrame I} {r : ∀ b, Run I (w.word b)}
    {τ : w.B → I → Badge → ℝ} {v : I → ℝ} {c : ℝ} (hc : 0 < c) (hv : ∀ i, c ≤ v i)
    (dur : ∀ b, Duration.Flexible (r b).station (w.badges b) U v (τ b)) :
    ∃ W : I → ℝ, v ≤ W ∧ Tendsto W U.f atTop ∧
      ∀ b, Duration.Flexible (r b).station (w.badges b) U W (τ b) := by
  let J := Σ b, ↥(w.badges b)
  have : Nonempty J :=
    let b : w.B := Classical.ofNonempty
    let ⟨_,h⟩ := (w.word b).nonempty
    ⟨b, _, h⟩
  obtain ⟨W,grow,lim,flat⟩ := Lab.horizon (B := J) hc hv
    (fun j i => Fintype.card (((r j.1).station.micro i j.2).Leaf))
    (fun j i => τ j.1 i j.2)
    (fun j => (dur j.1).positive.mono fun _ p => ⟨by positivity, p _ j.2.2⟩)
    (fun j => (dur j.1).ratio j.2)
  exact ⟨W,grow,lim,fun b => ⟨(dur b).positive,fun j => flat ⟨b,j⟩⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
