module

public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Admissible salt

A unary probe-fee a priori needn't be drawn on the model base used for
pricing. What matters is that it *can be drawn* as a valid fee on some
available province which also supports transporting fees from the old
one. The evaluation worlds need agree only where actually used (on
poses at the current quake).

This permits detector constructions using deeper and deeper unary
probes without requiring one all-seeing base.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

variable (s : Spire l)

def Grows (P P' : Province l) : Prop :=
  ∀ y g, P.O.Live y g →
    ∃ g', P'.O.Live y g' ∧
      g' ∘ P'.site s.q = g ∘ P.site s.q

theorem grows_refl (P : Province l) : Grows s P P :=
  fun _ g h => ⟨g,h,rfl⟩

def Salty (P : Province l) (allows : Province l → Prop)
    (f : s.q.Pair → ℝ) : Prop :=
  ∃ P', allows P' ∧ Grows s P P' ∧
    ∃ u, P'.O.Valid u ∧ f = u ∘ P'.site s.q

/-- Projection from the joint pose. -/
def endslot (side : Bool) (x : s.Pair) : s.q.Pair :=
  if side then x.2 else x.1

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
