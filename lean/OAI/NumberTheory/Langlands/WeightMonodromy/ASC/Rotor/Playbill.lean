module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TupleLoss
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Duo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCost.Cost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
public import OAI.NumberTheory.Langlands.Base.Prime

/-! The concert's price guarantees. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith GaloisReciprocity
open Winding Mixed

variable {B : Base} [Ambient B.R] {S : Static} {M : Mount S B.R}
    {K : GField}

/-- Width drum tape/slot source of a spindle. -/
abbrev stage {R} (s : Spindle R) (K : GField) (w : ℝ) : EpochWire R K.G :=
  ⟨s.X w, s.slot w K⟩

/-- The spindle's emitter reel. -/
abbrev shows {R} (s : Spindle R) (K : GField) := spool (stage s K)

/-- The two surgery places. -/
abbrev ends (B : Base) (p : Bool → Nat.Primes) (i) := B.prime (p i)

/-- Places coprime to both surgery places. -/
def lobby (B : Base) (p : Bool → Nat.Primes) : Set B.R.Place :=
  {v | ∀ i, v.Coprime (ends B p i)}

variable [LMS.CompletionTheory.{0}] [FormComplete B.R]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Spindle B.R) (h : M.Valid) (C : Climate S)
    (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) {p : Bool → Nat.Primes}
    (l : ∀ i, Halo (ends B p i))

/-- A pair of pins that also have primary payment on high graph windings. -/
def Duet (b : ℝ) (n : ℕ) {I : Type} [Finite I]
    (r : Recipe K.G I) (τ : ℝ) : Prop :=
  ∃ z : ∀ i, Pin (ends B p i) M.r r.stock, Duo h C l r z τ ∧
    ∀ d : Drum B.R K, d.toEpochWire = stage s K d.w → ∀ i : I,
      WindPay (pattern h C) ρ b (p false) K d.w d.bundle d.slot n (τ * r.theta)
        (hub r) (tip r i) (ends B p false).canSpec.loss
        (d.bell (l false) (z false).hot (.left r.Hot (r.Phase i)))

/-- Low unpatched cost and high sensor-adjusted price inputs. -/
def Concert : Prop :=
  ∃ a b, WindCost B (pattern h C) ρ ⊥ a ∧
    ∀ (K : GField) (n : ℕ) (I : Type) [Finite I] (r : Recipe K.G I),
      Live r ℓ n → 0 < r.theta → ∀ τ, 0 < τ →
      Duet s h C ρ l b n r τ

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
