module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Dance

/-!
# Tightness through batching

Use the test hypothesis in the slot of a complex by writing
the differential in its rack. Then batch up in the other slot.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

variable [GeneralizedBooleanAlgebra M] (Ω : M)
  {I : ℕ → Type} [∀ k, Finite (I k)] {J : Type} [Finite J]

/-- Saturation on X chain at one Y observation. -/
def FlightX (i : ℕ → ix x) (δ : ∀ k, Mor (w (i k)) (w (i (k+1))))
    (j : ix y) (U : Sb (w j)) : Prop :=
  Funded Ω (fun k => K g j (i k)) (fun k => pad (w (i k)) U)
    (fun k => w j ◁ₐ δ k)

/-- Saturation on Y chain at one X observation. -/
def FlightY (j : ℕ → ix y) (U : ∀ k, Sb (w (j k)))
    (δ : ∀ k, Mor (w (j k)) (w (j (k+1)))) (i : ix x) : Prop :=
  Funded Ω (fun k => K g (j k) i) (fun k => pad (w i) (U k))
    (fun k => δ k ▷ₐ w i)

theorem flightX_spin (a : ∀ k, I k → x.ix)
    (d : ∀ k l i, Mor (x.wire (a k i)) (x.wire (a (k+1) l))) (j U) :
    FlightX g Ω (fun k => pack (a k))
      (fun k => spinMat (a k) (a (k+1)) (d k)) j U ↔
    Tight Ω (fun k i => K g j (one (a k i)))
      (fun k i => pad (w (one (a k i))) U)
      (fun k l i => w j ◁ₐ d k l i) :=
  spin (fun k => splitX (a k) (w j)) (fun k => kerX g (a k) j)
    (fun k => padX (a k) U) (fun k => entryX (a k) _ (d k) (w j))

theorem flightY_spin (a : ∀ k, I k → y.ix)
    {U : ∀ k, Sb (w (pack (a k)))} {V : ∀ k j, Sb (w (one (a k j)))}
    (v : ∀ k, Fans (rack (a k)) (U k) (V k))
    (d : ∀ k l j, Mor (y.wire (a k j)) (y.wire (a (k+1) l))) (i) :
    FlightY g Ω (fun k => pack (a k)) U
      (fun k => spinMat (a k) (a (k+1)) (d k)) i ↔
    Tight Ω (fun k j => K g (one (a k j)) i)
      (fun k j => pad (w i) (V k j))
      (fun k l j => d k l j ▷ₐ w i) :=
  spin (fun k => splitY (a k) (w i)) (fun k => kerY g (a k) i)
    (fun k => padY (a k) _ (v k)) (fun k => entryY (a k) _ (d k) (w i))

theorem flightX_mix (c : Calm g Ω)
    (b : J → y.ix) {U V} (v : Fans (rack b) U V)
    (i δ) (h : ∀ j, FlightX g Ω i δ (one (b j)) (V j)) :
    FlightX g Ω i δ (pack b) U :=
  mix (X := fun j k => w (one (b j)) ⊗ₒ w (i k))
    (L := fun j k => K g (one (b j)) (i k))
    (V := fun j k => pad (w (i k)) (V j))
    (d := fun j k => w (one (b j)) ◁ₐ δ k)
    (fun k => splitY b (w (i k))) (fun k => kerY g b (i k))
    (fun _ => padY b _ v) (fun k => linesY b (δ k)) (fun _ _ => c _ _) h

theorem flightY_mix (c : Calm g Ω)
    (a : J → x.ix) (j U δ) (h : ∀ i, FlightY g Ω j U δ (one (a i))) :
    FlightY g Ω j U δ (pack a) :=
  mix (X := fun i k => w (j k) ⊗ₒ w (one (a i)))
    (L := fun i k => K g (j k) (one (a i)))
    (V := fun i k => pad (w (one (a i))) (U k))
    (d := fun i k => δ k ▷ₐ w (one (a i)))
    (fun k => splitX a (w (j k))) (fun k => kerX g a (j k))
    (fun k => padX a (U k)) (fun k => linesX a (δ k)) (fun _ _ => c _ _) h

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
