module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.TableAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Armed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Broadcast

/-!
# Airwaves

Geometric rows/columns with affordable windings and broadcasts
satisfying pitch recurrences provide a loadable terrain.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter
variable {E : Type} [Field E] [NumberField E]

structure Radio (m : Modem E) where
  g : Geo
  c : Climate g.S
  b : Broadcast m g

variable {m : Modem E} {n : ℕ} {S : Set Nat.Primes}

structure Radio.Ready (r : Radio m) (P : m.Kit n S) (w a : ℕ) (s : Scale) : Prop where
  sound : r.g.F.Sound
  good : ∀ p ∈ S, r.g.K.good p
  span : r.g.C.FiniteSpan
  budget : r.g.C.Budget s (s.M ^ w)
  climate : r.c.Valid
  ok : r.b.OK P s
  armed : Angular.Armed r.g.F r.c r.b.α r.b.β a (s.M ^ 83)

/-- Airwaves for any fixed kitchen class Q. -/
def Airwaves (Q : Geo → Prop) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (m : Modem E), 0 < m.k →
  ∀ (n : ℕ), 0 < n → ∀ (S : Set Nat.Primes), Sᶜ.Finite →
  ∀ (P : m.Kit n S) (w a : ℕ),
  (∀ᶠ M : ℕ in atTop, ∃ r : Radio m, Q r.g ∧ r.Ready P w a ⟨M⟩) →
  ∃ t : Terrain, t.good = S ∧ t.N = m.period n ∧ Table.Loadable t m.d P.c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
