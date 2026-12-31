module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last

/-! # Presentable prism: final point of the comparison -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {R : Route}

abbrev Route.γ (R : Route) := lens R.G (R.X 1) 0

def portable (R : Route) (B : Set (R.X 1).Act) : Prop :=
  R.carry 1 B ∧ ∀ X ∈ B, Dry R.G (R.X 1) X

/-- PP presentation of κ and h tests; intended at floor f.
All arrows into N are tested only on the heart (= degree-zero
cohomology). `Tests` below is final sign masks only. -/
structure Printed (R : Route) (E : R.LastEdge) (tags : Tags E.S)
    (A : Coals₀ (R.X 1)) (g : Prism R (E.L.obj A.val))
    (W U V : (R.X 1).Act) (η : ℝ) : Prop where
  zero : let Q := R.Q 0
    ∃ l : A.val ⟶ R.γ.obj W, let d := E.L.map l ≫ E.β.app W
      g.κ ≫ d = 0 ∧ Q.rk R.f g.κ + Q.rk R.f d = Q.r R.f (E.L.obj A.val)
  sign : let Q := R.Q 0
    ∃ (d : V ⟶ U) (N : (R.X 0).Act) (i : g.X ⟶ N) (c : E.S.obj U ⟶ N),
      E.S.map d ≫ c = 0 ∧ Q.rk R.f i = Q.r R.f g.X ∧
      Q.r R.f (E.S.obj U) ≤ Q.rk R.f (E.S.map d) + Q.rk R.f c + η ∧
      ∀ s, g.x.signs.ok s → ∃ (l : A.val ⟶ R.γ.obj U) (m : E.S ⟶ E.S),
        Tests tags m ∧ Q.rk R.f
          (g.h ≫ g.x.p.sign s ≫ i -
            g.κ ≫ E.L.map l ≫ E.β.app U ≫ m.app U ≫ c) ≤ η

/-- Glinting films are available frequently, with the total mass
budget known before deciding the long-comparison accuracy η and
the three input families. -/
def Prints (s : Show R) (E : R.LastEdge) (tags : ℕ → Tags E.S) (b ε : ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ η : ℝ, 0 < η →
    ∃ bw bu bv : Set (R.X 1).Act, portable R bw ∧ portable R bu ∧ portable R bv ∧
      ∃ᶠ t in atTop, ∃ A : Coals₀ (R.X 1), ∃ g : Prism R (E.L.obj A.val),
        g.Glint s t b ε ∧ (R.Q 0).mass (E.L.obj A.val) ≤ H ∧
        ∃ W ∈ bw, ∃ U ∈ bu, ∃ V ∈ bv, Printed R E (tags t) A g W U V η

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
