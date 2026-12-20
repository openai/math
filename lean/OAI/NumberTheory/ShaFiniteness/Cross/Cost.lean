module

public import OAI.NumberTheory.ShaFiniteness.Cross.Dose
public import OAI.NumberTheory.ShaFiniteness.FS.Charge

/-!
# Slot costs on charged masks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.FS.Dose
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
variable {D : Script} [TapeTheory] [FlagTheory.{1}] {S : FS D} {p : Nat.Primes}
variable (R : S.Dose p) (s : S.menu)

/-- Charged canonical bundle on slot. -/
abbrev can (w : ℝ) := S.charged R.hist s w

/-- Slot trace after charging. -/
abbrev bar (u : FinEmb D.K p) (P : ℝ) :=
  (R.can s s.val.width).trace ⟨p,u⟩ P

def cost (M : (S.slot s).obj.Cut) : ℝ :=
  ((S.slot s).can s.val.width).mass - (R.can s s.val.width).price M +
    s.val.rate * pair (R.quoteOn s) (indic M)

end OAI.NumberTheory.ShaFiniteness.FS.Dose
