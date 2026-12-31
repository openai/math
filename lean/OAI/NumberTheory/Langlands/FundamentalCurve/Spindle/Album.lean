module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve

/-!
# Album: the riding ledger

During the stop, we are given passive equipment, encoded only by the
labels and variance bounds they issue on grades. They are calibrated
so that the labels have mean zero; we can scale, take products, issue
fair coins. This API is set up so that sector choices and section-width
variance estimates (later used to drive the marker construction) suffice.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable (S : Stage M N C)

/-- Passive policy. Tokens authorize various grades with labels and variance bounds.
A token itself incorporates the shared data when varying the grade. -/
structure Album where
  Token : ∀ {X : C}, Sheet S X → Type 1
  rides : ∀ {X : C} {s : Sheet S X}, Token s → ∀ {n : ℕ}, FlagChain (Sb X) n →
    (Fin n → Triple) → (Plane → ℝ) → Prop

variable {S}
variable [Measured C] [LengthComplete C]

/-- Tree-product flag, with the flag on the right chosen adaptively. -/
def Graft {X Y : C} {n : ℕ} {m : Fin n → ℕ} {k : ℕ}
    (F : FlagChain (Sb X) n) (H : ∀ i, FlagChain (Sb Y) (m i))
    (e : ((i : Fin n) × Fin (m i)) ≃ Fin k) (G : FlagChain (Sb (X ⊗ₒ Y)) k) : Prop :=
  ∀ i j,
    G.lo (e ⟨i, j⟩) = (F.lo i).tensor ⊤ ⊔ (F.hi i).tensor ((H i).lo j) ∧
    G.hi (e ⟨i, j⟩) = (F.lo i).tensor ⊤ ⊔ (F.hi i).tensor ((H i).hi j)

namespace Album

variable (b : Album S)

def Coin {X : C} {s : Sheet S X} (tok : b.Token s) (q : Triple) : Prop :=
  ∃ n, ∃ F : FlagChain (Sb X) n, ∃ r,
    (Sleeve.mk s n F).Valid ∧ (∀ i, r i = q ∨ r i = -q) ∧ b.rides tok F r 0

structure Valid : Prop where
  quality {X} {s : Sheet S X} {tok : b.Token s} {n} {F : FlagChain (Sb X) n} {r w} :
    b.rides tok F r w → (Sleeve.mk s n F).Valid →
    (∀ j, ∑ i, F.mass i * r i j = 0) ∧ ∀ x, 0 ≤ w x
  coin (j : Fin 3) :
    ∃ (X : C) (s : Sheet S X) (tok : b.Token s),
      b.Coin tok 0 ∧ b.Coin tok (Pi.single j 1)
  scale {X} {s : Sheet S X} (tok : b.Token s) (a : ℝ) : 0 ≤ a →
    ∃ next : b.Token s,
    ∀ {n} {F : FlagChain (Sb X) n} {r w}, b.rides tok F r w → (Sleeve.mk s n F).Valid →
      b.rides next F (a • r) (a^2 • w)
  tree {X Y} {s : Sheet S X} {t : Sheet S Y} (tok : b.Token s) (tok' : b.Token t) :
    s.Valid → t.Valid → 0 < len C X → 0 < len C Y →
    ∃ next : b.Token (s.tensor t),
    ∀ {n} {m : Fin n → ℕ} {F : FlagChain (Sb X) n} {H : ∀ i, FlagChain (Sb Y) (m i)}
      {r w} {r' : ∀ i, Fin (m i) → Triple} {w' : Fin n → Plane → ℝ},
      b.rides tok F r w → (∀ i, b.rides tok' (H i) (r' i) (w' i)) →
      (Sleeve.mk s n F).Valid → (∀ i, (Sleeve.mk t _ (H i)).Valid) →
      ∀ {k : ℕ} (G : FlagChain (Sb (X ⊗ₒ Y)) k) (e) (v : Fin k → Triple),
        Graft F H e G → (∀ i j, v (e ⟨i, j⟩) = r i + r' i j) →
        b.rides next G v (fun x => w x + ∑ i, (F.mass i / len C X) * w' i x)

end Album

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
