module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactRibbon
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Describes

/-!
# Hosts for measurement

We exhibit all our extensions as subobjects of duals of cohomology,
pulled back from the bases of given setups by power maps. For archimedean
certification we ask only compatibility with periods through specified
arrows to these "satellites"; `split` asks that we have an inclusion,
saturated on lattices and on the free modules underlying connections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Groups Matrix Betti RH

structure Fort (B : L.Base) where
  S : Setup
  h : Power B S.base (stretch S)
  e : S.AffFrame
  A : S.ComparisonData

variable {B : L.Base} {n F : Type}
  [DecidableEq n] [Fintype n] [DecidableEq F] [Fintype F]
  {I : Type} [Fintype I]

def Power.route {C : L.Base} {k : ℕ} (h : Power B C k)
    (r : Route B) : Route C := ⟨_, h.path r.path⟩

namespace Fort

variable (D : Fort B)

def native : Journey D.S.base D.S.indices where
  mon γ := (D.S.P.mon γ).val
  P r := D.A r.path

/-- Dual, pulled back. -/
def satellite : Journey B D.S.indices where
  mon γ := (glDual (D.S.P.mon (D.h.loop γ))).val
  P r := glDual (D.native.P (D.h.route r))

structure Ok : Prop where
  strong : D.S.Strong
  describes [StiffGeometry] : D.S.Describes D.e D.A

end Fort

def SplitMany {m : I → Type} [∀ i, Fintype (m i)]
    (f : ∀ i, Strand B n (m i)) : Prop :=
  ∃ g : ∀ i, Strand B (m i) n,
    (∑ i, (g i).b * (f i).b) = 1 ∧ (∑ i, (g i).d * (f i).d) = 1

namespace Ribbon

variable (R : Ribbon B n F I)

structure Hosts (D : I → Fort B)
    (f : ∀ i, Strand B (F ⊕ n) (D i).S.indices) : Prop where
  ok (i) : (D i).Ok
  embed (i) : (f i).Connects R.E (D i).satellite
  split : SplitMany f
  reader (i) : R.read i = (D i).S.P.η ᵥ* (f i).b

structure Ready (Ω : GL n ℂ) : Prop extends R.Shape Ω where
  nil : IsNilpotent (cuspRes R.N)
  hosts : ∃ D f, R.Hosts D f

end Ribbon

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
