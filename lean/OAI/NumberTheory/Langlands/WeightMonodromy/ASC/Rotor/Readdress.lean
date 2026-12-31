module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Blows
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette

/-! Changing the label set. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open GaloisReciprocity

variable {S : Static} {G G' I : Type}

abbrev along (P : Palette S G I) (f : G' → G) : Palette S G' I where
  toStock := P.toStock
  x g := P.x (f g)
  k g := P.k (f g)
  k' := P.k'
  cold := P.cold
  heat := P.heat
  latch := P.latch
  y i g := P.y i (f g)
  z := P.z
  hook i g h := P.hook i (f g) (f h)

variable {P : Palette S G I} {low : Rate S G P.core} {high : Rate S G P.full}
  {C B τ : ℝ}

theorem Blows.readdress (h : Blows P low high C B τ) (f : G' → G)
    {l : Rate S G' P.core} {u : Rate S G' P.full}
    (hl : ∀ b : Plate, b.OK → ∀ D d, l b (D ∘ f) d = low b D d)
    (hu : ∀ b : Plate, b.OK → ∀ D d, u b (D ∘ f) d = high b D d) :
    Blows (along P f) l u C B τ := by
  have hlow (b : Plate) (ok : b.OK) (D : G → S.Flag P.core) (R κ : ℝ) :
      exposure l b (D ∘ f) R κ = exposure low b D R κ := by
    unfold exposure
    simp_rw [hl b ok]
  constructor
  · intro b ok R κ hr pos le
    exact (hlow b ok P.x R κ).trans_le (h.packet b ok R κ hr pos le)
  · intro b ok R hr
    exact (hlow b ok P.k R 1).trans_le (h.keep b ok R hr)
  · intro b ok i bd d mono range lip
    exact (hu b ok (P.y i) d).trans_le (h.sensor b ok i bd d mono range lip)

variable [Finite I] {Y : Type} [Finite Y] {Q : ℕ} [NeZero Q]
  (w : Mixing Y Q I) (m : G → Knob Y Q)

theorem along_palette (f : G' → G) (c : Climate S) :
    along ((w.make m).palette c) f = (w.make (m ∘ f)).palette c := rfl

theorem frame_of_surjective {f : G' → G} (hf : Function.Surjective f)
    {c : Climate S} (h : (w.make (m ∘ f)).Frame c B) :
    (w.make m).Frame c B where
  theta_pos := h.theta_pos
  theta_le := h.theta_le
  hot := h.hot
  core := h.core
  y_hot i g := by
    obtain ⟨g', rfl⟩ := hf g
    exact h.y_hot i g'

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
