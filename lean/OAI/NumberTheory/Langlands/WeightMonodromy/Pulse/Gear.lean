module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Price
public import OAI.NumberTheory.Langlands.EN.SplitDefs

/-!
# Input for the passage step

A few lemmas of underlying entropy geometry, and realization
of board supports. This interface keeps the passage proof
independent of upstream implementation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab

/-- Outgoing test displacement against arbitrary spectator state.
We want control not just against emitters. -/
abbrev tailDisp {G : Geo finiteKit} {X : L}
    (x : State G X) (C : AL) (f : X → C) (z : State G C.lab) :=
  disp C ⟨f,trivial⟩ x z

class Gear : Prop where
  test_fst {G : Geo finiteKit} [Control G] [Split G] {X Y : L}
      (x : State G (X.prod Y)) (C : AL) (f : X → C) (z) :
    tailDisp (grade x).1 C f z ≤ tailDisp x C (fun a => f a.1) z
  test_snd {G : Geo finiteKit} [Control G] [Split G] {X Y : L}
      (x : State G (X.prod Y)) (C : AL) (f : Y → C) (z) :
    tailDisp (grade x).2 C f z ≤ tailDisp x C (fun a => f a.2) z
  grade_cost {G : Geo finiteKit} [Control G] [Split G] {X Y : L} {δ : ℝ} (hδ : 0 ≤ δ)
      (x : State G (X.prod Y)) :
    cost δ (grade x).1 + cost δ (grade x).2 ≤ cost δ x

  low_prod {G : Geo finiteKit} [Control G] {X Y : L}
      {x : State G X} {y : State G Y} {t} :
    LowAll x t → LowAll y t → LowAll (x ⊗ₑ y) t
  post {G : Geo finiteKit} [Control G] {X : L} {x : State G X}
      {A C : AL} {f : X → A} (g : A → C) {t} :
    Sees (Em.c G A t) x f → Sees (Em.c G C t) x (g ∘ f)

  lon_interp {G : Geo finiteKit} {X : L} (x : State G X) {t : ℝ}
      (h : t ∈ Set.Icc (0:ℝ) 1) :
    lon (interp 0 x t) = t * lon x
  emit_interp {G : Geo finiteKit} {X : L} {A : AL} {f : Map X A.lab} {x y x' y'} {t} :
    Emit (G := G) A f x y → Emit A f x' y' → t ∈ Set.Icc (0:ℝ) 1 →
    Emit A f (interp x x' t) (interp y y' t)

  low_interp {G : Geo finiteKit} {X : L} {x y : State G X} {t : ℝ} :
    LowAll x 0 → LowAll y 0 → t ∈ Set.Icc (0:ℝ) 1 → LowAll (interp x y t) 0

  board {ι : Type} [Finite ι] {g : ι → Geo finiteKit}
      {Q : ∀ i, Set (Test (g i))} {R : Type} {z : Ω → R} :
    (∀ i, Supported (used Set.univ) (Q i)) → Uses Set.univ z →
    ∃ b : Board, Nonempty (Tape b.slots) ∧
      (∀ i, Supported b.slots (Q i)) ∧ ReadsOnly b.slots z

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
