module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lobby

/-!
# Stationary pair aperture at common slate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slam

set_option autoImplicit false

open Filter
open scoped _root_.Topology

open Filigree Supply Stereo Clearance Anchor
open ArithmeticShtukas Choreo

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

abbrev Slate.pair (s : Slate S) : Twin := ⟨0, 1, s.G 0, s.G 1⟩

variable {s : Slate S} {a : S.QuakeShape} {q : ℕ}

lemma Polished.pair (h : Polished s a q) : s.pair.Good :=
  ⟨Nat.zero_ne_one, h.slots _, h.slots _⟩

structure Event (_s : Slate S) (g : Rise l Unit) where
  n : Cradle l (g.y ())
  w : S.clock.Panel → ℝ
  D : Domain S.clock
  card : TariffCard

abbrev Event.θ {g : Rise l Unit} (e : Event s g) : Tune l (g.y ()) :=
  ⟨s.pair, s.hub _, s.hub _, e.n, e.w, e.D, e.card, e.card.g⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slam
