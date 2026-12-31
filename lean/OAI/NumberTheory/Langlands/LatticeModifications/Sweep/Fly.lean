module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Motor
public import OAI.NumberTheory.Langlands.BUP.Tempo
import OAI.NumberTheory.Langlands.Wind
import OAI.NumberTheory.Langlands.Price.Compare

/-!
# Putting spins through bounded ultraproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter DSeries BUP

variable {I : Type} {U : UFrame I}
variable {A B : I → DGCat.{0}} [∀ i, Stable (A i)] [∀ i, Stable (B i)]
variable {X Y : DGCat.{0}} [Stable X] [Stable Y]
variable {P : Prices A} {Q : Prices B}
variable {p : Price X.triCat} {q : Price Y.triCat}
variable {f : ∀ i, A i ⟶ B i} {F : X ⟶ Y} {k η : ℝ}
variable (h : ∀ᶠ i in U.f, Spin (P i) (Q i) (f i).h k η)
include h

theorem moves_of_spin :
    (series U P).Moves (series U Q) (fun i => (f i).h) (1+1/128) k :=
  h.mono (fun _ s => Price.moves_delay s.exact
    ⟨fun _ _ g _ le => s.lower g (by linarith), fun _ _ => s.upper⟩ s.mass)

theorem fly (g : (series U P).Gives (series U Q) f p q F) :
    Spin p q F.h k η := by
  have e := h.mono (fun _ s => s.exact)
  have m := h.mono (fun _ s => s.mass)
  refine ⟨F.exact, ?_, ?_, g.mass (moves_of_spin h), ?_⟩
  · intro _ v
    obtain ⟨_,a,b⟩ := g v
    exact a.transport_ge b e m (h.mono fun _ s _ _ => s.lower)
  · intro _ v
    obtain ⟨_,a,b⟩ := g v
    exact a.transport_low b e m (h.mono fun _ s _ _ => s.upper)
  · intro v
    obtain ⟨_,a,b⟩ := g v
    exact le_of_tendsto_of_tendsto b.tendsto_Z.norm (a.tendsto_mass.const_mul _)
      (h.mono fun _ s => s.charge _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
