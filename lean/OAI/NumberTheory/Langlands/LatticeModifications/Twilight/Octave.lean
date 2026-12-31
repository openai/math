module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Trigger
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Instrument
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glove

/-!
# Auxiliary forecasts for the short style
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

variable {s : Style S} {f : Face} {x : Col → S.clock.Color}

def octave (x : Col → S.clock.Color) (A : Anchor.Cradle.auxShape S) (b : S.clock.Aux)
    (τ : Trigger S f) : S.Viol (S.Idx (some b)) :=
  S.instrument b (Int.castRingHom _) (A b) (S.dial (x τ.col) τ.variant) τ.shift

variable [S.InstrumentLaw]

theorem octave_step (A : Anchor.Cradle.auxShape S) (b) (τ : Trigger S f) :
    (octave x A b τ).Step :=
  InstrumentLaw.step ..

theorem Style.Short.octave_reads [HaveBridge]
    (h : s.Short p f x) (hr : s.Ready l)
    (A : Anchor.Cradle.auxShape S) (b) (τ : Trigger S f)
    (k : ℤ) (d) :
    let t := s.lag l x k
    let c : t.Center f := fun i => (s.nest l).pose hr.nest (t.venue.tag i) A d
    (octave x A b τ).Reads l (τ.path c (some b)) := by
  intro t c
  apply InstrumentLaw.reads _ _ _ (τ.site c) (Inlay.ints _)
  · change s.wind p k (.inr b) = Coil.beta p
    unfold Style.wind
    split <;> rfl
  · exact (h.clear _ τ.col.prop).1.basic
  · exact h.aux _ τ.col.prop b
  · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
