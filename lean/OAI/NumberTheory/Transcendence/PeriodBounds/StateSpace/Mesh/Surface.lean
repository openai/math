module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Fee
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Claims
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Decay

/-!
# StateSpace finite estimates interface

Inputs for the StateSpace laws assembly. Centered on the finite implementations
of real linear maps and their effects on finite states.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped Topology Kronecker

section
variable [Digit]

/-! ## E3: Implementation algebra -/

class CodeLaw : Prop where
  mono {ι : Type} [Fintype ι] {g : Matrix ι ι ℝ} {K L : ℝ}
      {n : ℕ} {p : Equiv.Perm (box ι n)} :
    Implements K g p → K ≤ L → Implements L g p

  compact {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set (Matrix ι ι ℝ)} (hS : IsCompact S) :
    ∃ K, ∀ g ∈ S, |g.det| = 1 → ∀ n : ℕ, ∃ p : Equiv.Perm (box ι n), Implements K g p

  near_one (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ K, ∀ n : ℕ, ∀ᶠ g : Matrix ι ι ℝ in 𝓝 1, |g.det| = 1 →
      Implements K g (Equiv.refl (box ι n))

  one (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ K, ∀ n : ℕ, Implements K 1 (Equiv.refl (box ι n))

  translation (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ K, ∀ n : ℕ, ∀ z : box ι n, Implements K 1 (Equiv.addRight z)

  integral {ι : Type} [Fintype ι] [DecidableEq ι]
      {g : Matrix ι ι ℤ} (hg : IsUnit g.det) :
    ∃ K, ∀ n : ℕ,
      Implements K (g.map (Int.castRingHom ℝ)) ((Region.radius n).aut hg).toEquiv

  perm {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ ι) :
    ∃ K, ∀ n : ℕ,
      Implements K ((1 : Matrix ι ι ℝ).submatrix e.symm id)
        ((radial n).relabel e).toEquiv

  trans (ι : Type) [Fintype ι] [DecidableEq ι] (J K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p q : Equiv.Perm (box ι n)} {g h : Matrix ι ι ℝ},
      |g.det| = 1 → |h.det| = 1 →
      Implements J g p → Implements K h q →
      Implements L (h * g) (p.trans q)

  symm (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 →
      Implements K g p →
      Implements L g⁻¹ p.symm

  reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
      (e : ι ≃ κ) (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 →
      Implements K g p →
      let r := ((radial n).relabel e).toEquiv
      Implements L (g.submatrix e.symm e.symm)
        (r.symm.trans (p.trans r))

  prod (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (J K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {q : Equiv.Perm (box κ n)}
      {g : Matrix ι ι ℝ} {h : Matrix κ κ ℝ},
      |g.det| = 1 → |h.det| = 1 →
      Implements J g p → Implements K h q →
      let r := (radial (ι := ι ⊕ κ) n).divide.toEquiv
      Implements L (Matrix.fromBlocks g 0 0 h)
        (r.trans ((p.prodCongr q).trans r.symm))

  power (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 → Implements K g p →
      let r := (radial (ι := κ × ι) n).rows.toEquiv
      Implements L ((1 : Matrix κ κ ℝ) ⊗ₖ g)
        (r.trans ((Equiv.piCongrRight (fun _ => p)).trans r.symm))

  /-- Lift by one digit at each end. -/
  lift (ι : Type) [Fintype ι] [DecidableEq ι] (K : ℝ) :
    ∃ L, ∀ {n : ℕ} {p : Equiv.Perm (box ι n)} {g : Matrix ι ι ℝ},
      |g.det| = 1 → Implements K g p →
      ∃ q : Equiv.Perm (box ι (n+1)), Implements L g q ∧
        ∀ {A : Arena} (t : Therm) (h : radial (ι := ι) n ≤ radial (n+1)) (x : A (box ι n)),
          run q (DigitBand.grow t h x) = DigitBand.grow t h (run p x)

end

class CodeFacts : Prop where
  law [Digit] : CodeLaw

attribute [instance] CodeFacts.law

theorem Implements.mono [Digit] [CodeLaw] {ι : Type} [Fintype ι]
    {K L : ℝ} {g : Matrix ι ι ℝ} {n} {p : Equiv.Perm (box ι n)}
    (h : Implements K g p) (h' : K ≤ L) : Implements L g p :=
  CodeLaw.mono h h'

namespace StateSpace
open Arena

/-- E2: comparing adjacent bands. -/
class WarmNext : Prop where
  warm_next [Digit] (ι : Type) [Finite ι] (w : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
      ∀ {n : ℕ}, b.Ready (R+1) n →
      ∀ h : radial (ι := ι) n ≤ radial (n+1),
        dist (warmOn t v (radial (n+1)))
          (DigitBand.grow t h (warmOn t v (radial n))) ≤ b.fee n

/-- E4: comparing nested slices. -/
class SliceComparison : Prop where
  slice_compare [Digit] (ι : Type) [Finite ι] (w : ℝ) (a : Bond) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {S : ℝ} {x : StateSpace A t ι}, x.Close a S →
      ∀ {n}, b.Ready S n → ∀ {B C : DigitBand ι}, radial n ≤ B →
      ∀ (h : B ≤ C) (s : t.Span),
       dist (Arena.lowOut (x.restrict C) (A.anchor _ s))
         (DigitBand.grow (t.bottom s) h (Arena.lowOut (x.restrict B) (A.anchor _ s))) ≤ b.fee n ∧
       dist (Arena.highOut (x.restrict C) (A.anchor _ s))
         (DigitBand.grow (t.top s) h (Arena.highOut (x.restrict B) (A.anchor _ s))) ≤ b.fee n

/-- For E7 estimates and §F: transferring
a distance-type bound from pools to Reynolds. -/
class PoolPass : Prop where
  pass_fee [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {X : Type} [Alphabet X] [AddCommGroup X]
      (u : ℝ) (p : Equiv.Perm X) (x : A X) (f : A X → ℝ) (K : NNReal) {b : ℝ}
      (h : ∀ (Y : Type) [Alphabet Y], ∃ f' : A (Y × X) → ℝ,
        Fee K f' ∧ (∀ z, f z ≤ f' (A.anchor Y u ⊠ z)) ∧
          ∀ g, f' (poolTurn u p x g) ≤ b) :
    f (run p (reynolds u x)) ≤ b

/-- E7 rotation estimates. The estimates themselves are uniform in
the replica count, but not the rate in n past which they are valid. -/
class Rotation : Prop where
  rotation [Digit] (ι : Type) [Fintype ι] [DecidableEq ι] (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (g : Matrix (κ × ι) (κ × ι) ℝ),
      star g * g = 1 → ∀ {p}, BatchCode g p →
      ∀ i : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop,
       let rawPower : A (box (κ × ι) n) := (radial n).pile (fun _ => raw t v n)
       let x := run (p n) (reynolds t.u rawPower)
       let δ := √(Nat.card κ) * a.fee i + 4 * ε
       ∀ y, dist x y ≤ ε → Caps t.l t.u y →
         dist y ((radial n).step A t 0) ≤
           √(Nat.card κ) * (dist (AmbientSpace.embed t v) (AmbientSpace.step A t ι 0) + C) + 3 * ε ∧
         (radial n).Split t .low (-2 * (R:ℤ) - i) y δ ∧
         (radial n).Split t .high i y δ

/-! ## Auxiliary §F estimates -/

section
variable [Digit]

/-- Active addition by c times a label, rounded. One wire. -/
def roundOne (c : ℝ) {n : ℕ} (x : box Unit n) : box Unit n :=
  fun i => round (c * (ZMod.val (x i) : ℝ))

def roundedShear (c : ℝ) (n : ℕ) : Equiv.Perm (box (Unit ⊕ Unit) n) :=
  let r := (radial (ι := Unit ⊕ Unit) n).divide.toEquiv
  r.trans ((byKey (fun x => Equiv.addRight (roundOne c x))).trans r.symm)

end

class ShearOne : Prop where
  rounded_shear [Digit] :
    ∃ K, ∀ {c : ℝ}, 0 ≤ c → c ≤ 1 → ∀ n : ℕ,
     Implements K (Matrix.fromBlocks 1 0 (c • (1 : Matrix Unit Unit ℝ)) 1) (roundedShear c n)

  /-- Fractional-part discrepancy. -/
  round_carry [Digit] {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (n : ℕ) :
    let t (x : box Unit n) := Int.fract (x.xy ())
    ∃ err : box Unit n → ℝ,
      (∀ x, |err x| ≤ ((Digit.val : ℝ) ^ n)⁻¹) ∧
      ∀ x y, ∃ r : Set.Icc (-5 : ℤ) 5,
        t (y + roundOne c x) - t y - c * t x =
          Int.fract (c * (⌊x.xy ()⌋ : ℤ)) + err x + (r : ℤ)

/-- Bounded action on Euclidean vectors. -/
def L2Bound {ι : Type} [Fintype ι] (L : ℝ) (g : Matrix ι ι ℝ) : Prop :=
  ∀ x, ∑ i, (g.mulVec x i)^2 ≤ L^2 * ∑ i, (x i)^2

/-- Piecewise tracking in physical coordinates. With bounded operator norm
the fractional-part discrepancy is controlled with bounded extra entropy per
coordinate. Uniform in spectator and spectator-controlled translations.
Also a direct step-motion bound (here too no need to bound inverse norm).

The radius threshold implicit in eventual quantification need not be
uniform; it may depend on the dimension and the implementation. -/
class StepMotion : Prop where
  residual [Digit] (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℝ},
      |g.det| = 1 → L2Bound L g →
      ∀ {p}, BatchCode g p →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
       ∀ {Y : Type} [Alphabet Y] (s : Y → box ι n),
        let w (x : box ι n) := fun i => Int.fract (x.xy i)
        let old (z : Y × box ι n) := (z.1, fun i => ⌊z.2.xy i⌋)
        ∃ f : Y × box ι n → ι → ℝ,
          shannon (fun z => (old z, f z)) - shannon old ≤ C * Nat.card ι ∧
          ∀ y x, dist (w (p n (x - s y)) - g.mulVec (w x)) (f (y,x)) ≤ ε
  step_code [Digit] (L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {g : Matrix ι ι ℝ},
      |g.det| = 1 → L2Bound L g →
      ∀ {p}, BatchCode g p →
      ∀ᶠ n in atTop, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] (t : Therm),
       let x : A (box ι n) := (radial n).step A t 0
       dist (run (p n) x) x ≤ C * t.width * √(Nat.card ι) ∧
        ∀ {Y : Type} [Alphabet Y] (s : Y → box ι n),
          dist (poolTurn t.u (p n) x s) (A.anchor Y t.u ⊠ x) ≤
            C * t.width * √(Nat.card ι)

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
