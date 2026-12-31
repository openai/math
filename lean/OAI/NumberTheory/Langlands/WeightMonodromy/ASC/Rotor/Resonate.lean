module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Feed
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
import OAI.NumberTheory.Langlands.RankHomScore

/-!
Propagation of exactness on one cell from the graph reading and
the noise-only wire.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity

variable {S : Static} {a : ℝ}

theorem Motion.run_port (m : Motion a) {A B : Alphabet} (p : Port A B) (x : S.Flag A) :
    m.run (S.run p x) = S.run p (m.run x) :=
  Score2.ext (congrArg Score.ge ((S.pushHom p).mapScore_map x.toScore _ m.mono).symm)

namespace Basin

variable {A E : Alphabet} {D : S.Flag A → ℝ} {B : ℝ}

/-- Exactness for all payment speeds ≤ 1. -/
def ExactOne (D : S.Flag A → ℝ) (a B : ℝ) (x : S.Flag A) : Prop :=
  ∀ m : Motion a, LipschitzWith 1 m.age → Full D a B (m.run x)

/-- All ages from a static wire pay exactly. -/
def ExactWire (D : S.Flag A → ℝ) (a B : ℝ) (f : Port E A) : Prop :=
  ∀ x ∈ Ages (S.Cut E) a, Full D a B (S.run f x)

theorem exact_add_wire (hD : Basin D a B)
    {x : S.Flag A} (hx : ExactOne D a B x)
    {f : Port E A} (hf : ExactWire D a B f) (y : S.Flag E) :
    ExactOne D a B (x + S.run f y) := by
  intro m lip
  apply hD.feed lip.continuous
  · intro t
    apply hx
    intro u v
    change edist (m.age (u+t)) (m.age (v+t)) ≤ _
    exact (lip _ _).trans (by rw [edist_add_right])
  · intro t
    rw [Motion.run_port]
    exact hf _ ((Motion.jump hD.cap t).ages y)

theorem resonate (hD : Basin D a B) {C : Climate S}
    {Z : Alphabet} {read : Port Z A} {noise : Port E A} {t : ℝ}
    (main : ExactOne D a B (C.tag read t)) (extra : ExactWire D a B noise) :
    ExactOne D a B (resonant C read noise t) :=
  let z := C.thermal E (-t)
  hD.exact_add_wire
    (hD.exact_add_wire (hD.exact_add_wire main extra z) extra z)
    extra (C.thermal E t)

end Basin
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
