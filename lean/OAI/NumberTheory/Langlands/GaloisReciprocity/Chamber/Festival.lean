module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coupon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Magma
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI

/-!
# Chamber festival setup

Enter with a muted network, its recurrence and winding estimates;
also the warm aperture price law and payload.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

/-- Network with sky and pad -/
structure Festival (m : Modem E) (s : Frame U) extends Network m s where
  sky : ∀ i, Skyview (toNetwork.g i)
  pad : I → Alphabet

namespace Festival

variable (f : Festival m s)

structure Sound : Prop where
  valid : f.Valid
  k : 0 < m.k
  reprise : f.Reprises
  offers : f.Offers f.pad
  strong : U.Strong ℝ
  sound (i) : (f.g i).F.Sound
  good (i p) : p ∈ f.S → (f.g i).K.good p
  skyview (i) : (f.sky i).Sound
  format : ∃ c > 0, ∀ i, (f.g i).Formatted c
  clear : s.ClearLaw f.y f.sky

def Goal := ∃ t : Terrain, t.good = f.S ∧ t.N = m.period f.n ∧ Table.Loadable t m.d f.c

end Festival


def Concert (P : Payload) : Prop :=
  ∀ {I : Type} {U : UFrame I} {E : Type} [Field E] [NumberField E] {m : Modem E}
    {s : Frame U} (f : Festival m s), f.Sound → P s f.g f.sky → f.Goal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
