module

public import OAI.NumberTheory.ShaAV.Seed.Request
public import OAI.NumberTheory.ShaAV.Seed.FieldBudget
public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaFiniteness.Pad.Iso

/-!
# Auxiliary origin and marked-root stages

Intermediate specifications for meeting the requests.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Real
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}

structure Origin (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (T : Twist (X.auto d)) (K : Amb) [NumberField K] (a : X) : Prop where
  le : F ≤ K
  grid : ∀ τ : X, u.D • τ = 0 → X.Rat K τ
  defined : T.Defined K a
  alg : X.Rat OAI.NumberTheory.ShaFiniteness.alg a
  height : X.height a ≤ ((u.D : ℝ)^2)⁻¹
  budget : StartBudget S u p K

def Origins (d : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  ∀ p M (T : Twist (X.auto d)), Input S u p M T →
    ∃ (K : Amb) (_ : NumberField K) (a : X), Origin S u p T K a

variable [NNData]

/-- Admissible order and marks for the root stage. -/
structure Marks (u : ParamV) (K : Amb) (m : ℕ)
    {ι : Type} [Fintype ι] (z : Pad p → ι → X) : Prop where
  pos : 0 < m
  size : (Fintype.card ι ≤ 1 ∧ m + u.Y ≤ ell u) ∨
    (Fintype.card ι ≤ 2 ∧ u.Y * (m+1) ≤ ell u)
  rat : ∀ e i, X.Rat (K ⊔ padQ e) (z e i)
  sep : ∀ e i j, i ≠ j → X.chord (.fin e) (z e i) (z e j) = 1
  cov : ∀ g, Fixes g K → ∀ e e', PadIso e e' g → ∀ i, X.act g (z e i) = z e' i

/-- Sections small globally at the indicated budget, and particularly small
in radius-1/p disks at marks. -/
def family (u : ParamV) (K : Amb) (m : ℕ) {ι : Type} (z : Pad p → ι → X) (R : ℝ) :
    Set (X → ℂ) :=
  {f | X.SmallSec 1 (ell u) X.act K (u.X * R * ell u) f ∧
    ∀ e i x, X.chord (.fin e) x (z e i) ≤ (p.val : ℝ)⁻¹ →
      X.fee 1 (ell u) (.fin e) f x ≤ (p.val : ℝ)⁻¹ ^ (m * X.e)}

def Roots (_ : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  ∀ (p : Nat.Primes), u.P ≤ log p.val → log p.val ≤ 2 * u.P →
    ∀ (K : Amb) [NumberField K], F ≤ K → StartBudget S u p K →
      ∀ (m : ℕ) {ι : Type} [Fintype ι] [Nonempty ι] (z : Pad p → ι → X), Marks u K m z →
        ∀ R : ℝ, 1 ≤ R → R ≤ u.P →
          X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z R) →
          ∀ r : ℝ, 0 ≤ r → (r + loss u) * (ell u : ℝ)^X.g ≤ (m : ℝ)^X.g →
          ∃ (L : Amb) (_ : NumberField L) (b : X),
            K ≤ L ∧ X.Rat L b ∧ RootBudget S u p L ∧ X.height b ≤ u.X^2 * R ∧
              ∀ i, Often L r (fun e : Pad p => X.chord (.fin e) b (z e i) < 1)

end SAV.Approx
