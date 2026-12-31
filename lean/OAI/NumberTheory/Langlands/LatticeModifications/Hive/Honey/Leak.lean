module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.Fr.Path

/-!
# Trajectory shear test at a single leg

A local column identity for distinguishing which split component
makes an elementary modification. Nothing about asymptotic pressures here.
This file: criterion and target statement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey

open Matrix FieldSetup

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

/-- Single variant delaying leg onset (thus first expansion in the read lane). -/
def groove (i : S.Leg) : S.clock.Variant :=
  some (.inl (S.clock.onset (.inl i), true))

/-- Delay in log units. -/
def delay (i : S.Leg) (t : S.clock.Color) : ℝ :=
  Real.log (1 + S.clock.slack t (S.clock.onset (.inl i)))

variable {S} {p : Nat.Primes}

/-- Diagonal split form of a rational endomorphism; extra divisibility on one
embedding in the false case. Plus commutation with the period's p-coordinate. -/
structure Splitter (α : GL S.Main ℚ) (l : S.Scope p) (σ : S.Emb) (x : Bool) :
    Prop where
  diagonal : ∃ c : S.Emb → (FrameC p)ˣ,
    (l.Bf * Fr.rat (Period.castQ _ α) * l.Bf⁻¹).val =
      Matrix.diagonal (fun i => (c (S.idxEmb i.2.2)).val) ∧
    (∀ e d, Fr.IsInt d (c e).val) ∧
    (x = false → ∃ z : FrameC p, (c σ).val = p.val * z ∧ ∀ d, Fr.IsInt d z)
  commute {a s} (X : l.Plate a s) : Commute (Period.castQ _ α) X.mainRat

/-- For a variant pair A,B of trajectories with B delayed:

* At depth `D` (assuming tag shallowness), the joined columns comprise A
  (`x=true`) or B (`x=false`). This will enable a test for detecting the split
  component used by leg `i`. The hypotheses on the coefficient vary depending
  on which of those answers we want.
* Height of A is height of B minus delay (does not even need shallowness).
-/
structure LeakLaw : Prop where
  positive {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {a : S.QuakeShape} {s t} (ht : Ordered p a s t) (i) : 0 < delay S i t
  leak {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {a : S.QuakeShape} {s t} (ht : Ordered p a s t)
    {X : l.Plate a s} (hx : X.Realized) {i : S.Leg}
    {α : GL S.Main ℚ} {x : Bool} (ha : Splitter α l (a.step i).factor x)
    (hb : x = true → ∃ β : GL S.Main ℚ, α.val + β.val = 1 ∧ Splitter β l (a.step i).factor false)
    (j : ℝ) :
    let A := (X.path (S.dial t none) none j).M
    let B := (X.path (S.dial t (groove S i)) none j).M
    (∀ D : ℝ, 0 ≤ D → X.Shallow (D * Real.exp (j - t (S.clock.onset (.inl i)))) →
      ∀ u : ℝ,
      let d := D * Real.exp (-u)
      Fr.span d (B u) ⊔ Fr.span d (Fr.rat (Period.castQ _ α) * A u) =
        Fr.span d (if x then A u else B u)) ∧
    Fr.height A = Fr.height B - delay S i t

end OAI.NumberTheory.Langlands.LatticeModifications.Hive.Honey
