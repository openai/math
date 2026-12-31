module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Align
public import OAI.NumberTheory.Langlands.LatticeModifications.Acoustic.Playbill

/-!
# Arithmetic hardware through deployment

Singletons and array offers: the value deployed for use in
the arithmetic criterion is *exactly* the image of the arithmetic
window obtained from interpreting the literal offer in the
arithmetic system. Register identification is by equality.

We state HEq to emphasize that whichever derivation of the register
equality is used, this identification holds.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Duration Supply Filter ArithmeticIntersections Arith

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}

variable [LengthComplete B.R.G]
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]
variable [Complete B.R]
variable (f : Festival B T R) (e : EncoreSeat (B.prime p))
variable {D : Vox R p e.C} (eqn : vox f e = D)

open Acoustic

variable (t : Terrain l y) (w : Sigils) (d : Badge → ℝ)

theorem packed_single (P : t.venue.Pose Z)
    (hd : ∀ b ∈ w.forget, 0 ≤ d b) {Ω h : ℝ} (hn : 0 ≤ Ω) (hw : h ≤ Ω) :
    ∃ X : Box (B.prime p) (f.lift.row 1 (address S R w)) Ω, rise X = printout f t w P d h ∧
      e.s.F.sub X ≍ ((inscription f e l y).deploy eqn).sample t w P d Ω h := by
  cases eqn
  obtain ⟨lo, hi⟩ := printout_mem f t w d P hd hn hw
  obtain ⟨X, hx⟩ := exists_rise hn lo hi
  refine ⟨X, hx, heq_of_eq ((read_rise_iff e.s hn X _).mp ?_)⟩
  rw [hx]
  exact (cash_inscription f e _ _ _ _ hd hn hw).symm

theorem packed (h : t.venue.Pose Z → ℝ) (a : Finset (t.venue.Pose Z))
    (hd : ∀ b ∈ w.forget, 0 ≤ d b) {Ω} (hn : 0 ≤ Ω) (hw : ∀ P ∈ a, h P ≤ Ω) :
    ∃ X : Box (B.prime p) (f.lift.row 1 (address S R w)) Ω,
      rise X = stack f t w d h a ∧
        e.s.F.sub X ≍ a.sup
          (fun P => ((inscription f e l y).deploy eqn).sample t w P d Ω (h P)) := by
  cases eqn
  obtain ⟨lo, hi⟩ := stack_mem f t w d h a hd hn hw
  obtain ⟨X, hx⟩ := exists_rise hn lo hi
  refine ⟨X, hx, heq_of_eq ((read_rise_iff e.s hn X _).mp ?_)⟩
  rw [hx]
  exact (cash_stack f _ _ _ _ _ e Ω hd hn hw).symm

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
