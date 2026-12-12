module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Basic
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed

/-!
# Normalization for the Tate period

Only the square is needed for §B. The specified roots are on
the abstract/algebraic side (not the p-adic side). For instance
one may take the usual complex exponentials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open Deep Arith.Local

def tSlot {p : ℕ} [Fact p.Prime] (η : Cyclo p qbar) (ι : qbar →+* Qpbar p) : ℂ :=
  pEmbed p ι (BD.t ((η.map ι).integral.map (algebraMap _ _)))

def pSlot {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : ℚ_[p] →+* ℂ :=
  (pEmbed p ι).comp (algebraMap _ _)

def TateSquare (t : Sys ⊥ Unit) : Prop :=
  ∀ p : Nat.Primes, ∃ η : Cyclo p qbar, ∀ ι, (t.pp p ι).val () () ^ 2 = tSlot η ι ^ 2

end OAI.NumberTheory.Transcendence.MumfordTate.B
