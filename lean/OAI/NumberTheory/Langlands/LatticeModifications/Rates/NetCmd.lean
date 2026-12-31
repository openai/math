module

public import OAI.NumberTheory.Langlands.LatticeModifications.Trigger
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.StationBand

/-!
# Issuing a detector net
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Supply EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}


/-- Request a detector on the worker films, along translated centers.
The nominal detector losses belong to the request. -/
structure NetCmd (S : FieldSetup F) (f : Face) (R : Reel S.clock) where
  Idx : Type
  [fin : Fintype Idx]
  trig : Idx → R.Slot → Trigger S f
  loss : Idx → ℝ

attribute [instance] NetCmd.fin

variable {R : Reel S.clock} {f : Face}

namespace NetCmd

variable (n : NetCmd S f R)
variable {t : Terrain l y}

abbrev film (c : t.Center f) (i : n.Idx) : R.Film S.chassis p :=
  fun j => (n.trig i j).path c (R.summand j.1)

def Hot (g : R.Groups) (a : g.Color) (c : t.Center f) (k : ℝ) : Prop :=
  ∀ i, ∀ j : g.Part (some a), (n.film c i j.val).Hot k

variable {K : LabelKit} {A : RateAtlas K} {G : Geo K}

def net (b : Band S.chassis R) (Q : Choir A G p) (g : R.Groups)
    (a : g.Color) (c : t.Center f) : Net G (b.bank A g (some a)) where
  Idx := n.Idx
  ray i := b.echo Q g (n.film c i) (some a)
  loss := n.loss

end NetCmd
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
