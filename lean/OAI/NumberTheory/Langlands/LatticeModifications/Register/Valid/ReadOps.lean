module

public import OAI.NumberTheory.Langlands.LatticeModifications.Register.Register
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Read

/-!
# Agreeing and blending register readings
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Register.Valid

variable {σ : Type} {L : Lab σ} {d : Direction L}
  {R : Register d} {dim : ℕ} {T : Tariff}
  (h : R.Valid dim T) {s t w : d.desk.Script}
include h

lemma read_agree (hs : d.desk.Sound s) (ht : d.desk.Sound t)
    (e : d.desk.Agree s t) (X) : R.read s X = R.read t X :=
  h.laws.unique ht (h.laws.of_agree hs (h.reads hs) e) (h.reads ht) X (h.top X)

lemma read_blend (hs : d.desk.Sound s) (ht : d.desk.Sound t) (hw : d.desk.Sound w)
    {z} (e : d.desk.Blend s t z w) (X) :
    R.read s X = R.read t X + z • R.read w X :=
  h.laws.blend hs ht hw (h.reads hs) (h.reads ht) (h.reads hw) e X (h.top X)

/-- Anything additive annihilating all Euler pieces annihilates
a reading. -/
lemma zero_of_piece {G : Type*} [AddCommGroup G] (f : d.desk.Poly →+ G)
    (hs : d.desk.Sound s)
    (p : ∀ e a, (e,a) ∈ s → ∀ X, f (Euler.diff a (R.home.P.χ X)) = 0)
    (X) : f (R.read s X) = 0 := by
  refine h.laws.by_cases (q := fun Y => f (R.read s Y)) (f := fun _ => 0)
    (r := [d.desk.top]) hs (by simp) ?_ ?_ ?_ X ⟨h.top _,trivial⟩
  · intro A B C _ _ _ i
    dsimp only
    rw [h.charge_read hs i,map_add]
  · intro _ _ _ _ _ _ _
    exact (add_zero _).symm
  · intro e a i Y y
    rw [(h.reads hs).piece i Y y.1]
    exact p e a i Y

end Register.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
