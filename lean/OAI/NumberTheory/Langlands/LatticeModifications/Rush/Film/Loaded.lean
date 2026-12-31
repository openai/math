module

public import OAI.NumberTheory.Langlands.LatticeModifications.BasculeFreight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Bay.Landing

/-!
# The finale map takes travellers home
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Emission
open ArithmeticShtukas Mountain

variable {E : Type} [Field E] [NumberField E] {g : FieldSetup E}
variable {p : Nat.Primes} {l : g.Scope p}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {S : Script}

theorem freights [BareLaw] [HarborLaw] [Theme.GrowLaw] [CableKit] (q : Film l K S) :
    q.Freights := by
  intro I J U V R x b y e d n c F T w k i r shot a s X hx
  have h := shot.delivers
  obtain ⟨_, wall⟩ := h.wall
  have dock := h.board
  have bay := Bay.sendOff (h.air dock) wall.ground (h.fits dock wall)
    wall.fits wall.le shot.choir
  exact bay a hx

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
