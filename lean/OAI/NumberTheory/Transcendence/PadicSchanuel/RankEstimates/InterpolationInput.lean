module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.PolynomialDenominators
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTests
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ExponentialCoordinates

/-!
# Polynomials for the contact encoding

Construct the interpolation inputs from the contact equations, a polynomial
vanishing at the common parameter, and the arc and quotient polynomials.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction MvPolynomial

/-- One page of input data. -/
structure InterpolationInput (r : FilteredTestSystem) where
  f : Fin r.w → MvPolynomial (Coord r.n) ℤ
  g : MvPolynomial Unit ℤ
  path : Coord r.n → MvPolynomial Unit ℚ
  divide : Fin r.w → MvPolynomial Unit ℚ

namespace InterpolationInput

variable {r : FilteredTestSystem} (p : InterpolationInput r)

def N (j : r.Mons) : MvPolynomial Unit ℚ :=
  monoEval j.val p.path

def q (j : Fin r.w × r.Mons) : MvPolynomial Unit ℚ :=
  p.divide j.1 * p.N j.2

/-- Polynomials prescribing the jets, in the parameter and coordinate variables. -/
def jetPolynomials (out : Bool) : r.shape.In → MvPolynomial (Option (Coord r.n)) ℚ
  | .inl (.x j) =>
      if out then 0 else rename some (monoEval j.val X)
  | .inl (.i j) =>
      if out then 0 else rename some (map (Int.castRingHom ℚ) (p.f j.1) * monoEval j.2.val X)
  | .inl (.t j) =>
      if out then 0 else X none ^ j.val
  | .inl (.v j) =>
      if out then X none ^ j.val else 0
  | .inl (.b j) =>
      if out then -(X none ^ j.val) else
        rename (fun _ => none) (map (Int.castRingHom ℚ) p.g) ^ r.R * (X none ^ j.val)
  | .inl (.g j) =>
      if out then 0 else rename (fun _ => none) (p.N j)
  | .inl (.q j) =>
      if out then rename (fun _ => none) (p.q j) else 0
  | .inr j =>
      if out then 0 else rename some (monoEval j.val (fun l => -(X (.inr (r.sel l)) - 1)))

variable {I : Type}

open Filter

/-- Cost with denominators. -/
structure ScoreSystem (c : GrowthScale I) (D : I → ℕ) (pages : I → InterpolationInput r) : Prop where
  f (j) : c.PolynomialBounds (fun i => (pages i).f j) 0
  g : c.PolynomialBounds (fun i => (pages i).g) 0
  path (j) : BoundedDenominatorFamily c (1 - c.a / 2) D (fun i => (pages i).path j)
  divide (j) : BoundedDenominatorFamily c (1 - c.a / 2) D (fun i => (pages i).divide j)

namespace ScoreSystem

variable {c : GrowthScale I} {D : I → ℕ} {pages : I → InterpolationInput r}

lemma along (h : ScoreSystem c D pages)
    {J : Type} {V : Ultrafilter J} {u : J → I} (hu : Tendsto u V c.U) :
    ScoreSystem (c.along u hu) (fun j => D (u j)) (fun j => pages (u j)) where
  f j := (h.f j).along hu
  g := h.g.along hu
  path j := ⟨(h.path j).plot.along hu, hu.eventually (h.path j).clears⟩
  divide j := ⟨(h.divide j).plot.along hu, hu.eventually (h.divide j).clears⟩

lemma N (h : ScoreSystem c D pages) (j) :
    BoundedDenominatorFamily c (1 - c.a / 2) (D ^ r.R) (fun i => (pages i).N j) :=
  (BoundedDenominatorFamily.monomial (by linarith only [c.a_lt]) h.path j.val).pow_le
    (j.le.trans (Nat.sub_le ..))

lemma q (h : ScoreSystem c D pages) (j) :
    BoundedDenominatorFamily c (1 - c.a / 2) (D ^ (r.R + 1)) (fun i => (pages i).q j) := by
  rw [pow_succ']
  exact (h.divide j.1).mul (h.N j.2)

lemma jetPolynomialBounds (h : ScoreSystem c D pages) (out k) :
    BoundedDenominatorFamily c (if r.encodingShape.extra k then 1 - c.a / 2 else 0)
      (if r.encodingShape.extra k then D ^ (r.R + 1) else 1)
      (fun i => (pages i).jetPolynomials out k) := by
  have hx (j : r.Mons) : BoundedDenominatorFamily c 0 1 (fun _ => monoEval j.val X) :=
    BoundedDenominatorFamily.monomial_prefix le_rfl (fun k => BoundedDenominatorFamily.var le_rfl k) j.val
  have ht (j : Fin r.R) :
      BoundedDenominatorFamily c 0 1 (fun _ => X (none : Option (Coord r.n)) ^ j.val) :=
    (BoundedDenominatorFamily.var le_rfl none).pow_prefix le_rfl j.val
  rcases k with (⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩) | j <;> cases out
  · exact (hx j).rename some
  · exact BoundedDenominatorFamily.zero
  · exact ((BoundedDenominatorFamily.int (h.f j.1)).mul_prefix (hx j.2)).rename some
  · exact BoundedDenominatorFamily.zero
  · exact ht j
  · exact BoundedDenominatorFamily.zero
  · exact BoundedDenominatorFamily.zero
  · exact ht j
  · exact (((BoundedDenominatorFamily.int h.g).rename (fun _ => none)).pow_prefix le_rfl r.R).mul_prefix (ht j)
  · exact (ht j).neg
  · exact ((h.N j).pow_le (Nat.le_succ _)).rename (fun _ => none)
  · exact BoundedDenominatorFamily.zero
  · exact BoundedDenominatorFamily.zero
  · exact (h.q j).rename (fun _ => none)
  · have hu (l : Fin r.h) :
        BoundedDenominatorFamily c 0 1 (fun _ => -(X (.inr (r.sel l) : Coord r.n) - 1)) :=
      ((BoundedDenominatorFamily.var le_rfl _).sub (BoundedDenominatorFamily.one le_rfl)).neg
    exact (BoundedDenominatorFamily.monomial_prefix le_rfl hu j.val).rename some
  · exact BoundedDenominatorFamily.zero

end ScoreSystem
end InterpolationInput
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
