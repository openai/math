module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Story
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Loom.Loom

/-!
# Heat criterion for period transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay

open _root_.Filter

variable {r : Run} {b : Bay r} {u : ℕ → PosReal}

structure Volume.Firing (v : b.Volume u) : Prop where
  left (L θ) (D : ℝ) (hD : 1 ≤ D)
    (P T : Matrix r.C.Tags r.C.Tags r.Stripe) (c : ℕ → ℕ)
    (he : Run.Stripe.Emission r (r.fuel b.W₁ u) P T c)
    (T' : (Matrix r.C.Tags r.C.Tags v.R)ˣ)
    (hT : T.map v.binder.stripe = (T' : Matrix r.C.Tags r.C.Tags v.R)) :
    (Loom.blank r.C (v.book L θ)).BoilsLeft D (dilate L (b.sky ⟨u,L⟩))
      (P.map v.binder.stripe) T' ((Run.Stripe.column r c).map v.binder.stripe)
  right (D : ℝ) (hD : 1 ≤ D)
    (P : Matrix r.C.Tags r.C.Tags r.Stripe)
    (hf : Run.Stripe.Focus r (r.fuel b.W₁ u) P) :
    ∀ᶠ L in atTop, ∀ θ,
      (Loom.blank r.C (v.book L θ)).BoilsRight D (dilate L (b.sky ⟨u,L⟩))
        (P.map v.binder.stripe)

def Story.Furnace (g : b.Story) : Prop :=
  ∀ u, (g.vol u).Firing

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay
