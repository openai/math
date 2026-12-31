module

public import OAI.NumberTheory.Langlands.LatticeModifications.Register.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI

/-!
# Office register with horizontal translations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory Collapse Lab
open scoped NNRat

/-- Common pricing law for a fixed benchmark dimension. -/
def tariff (dim : ℕ) : Tariff where
  rate t := rate dim t.j t.c t.dep 1
  nonneg t := rate_nonneg dim t.j t.c t.dep 1

/-- The fare venue of the register, with marks by the debit directions. -/
structure Till {σ : Type} {L : Lab σ} (d : Direction L) where
  home : Venue d.cone
  mark : d.desk.E → Mark home.C

namespace Till

variable {σ : Type} {L : Lab σ} {d : Direction L} (T : Till d)

/-- Positive support on an object means some positive multiple
of the relief kills that object. -/
def sp (e : d.desk.E) (X : T.home.C.Obj) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (T.mark (n • e)).arrow X = 0

@[instance_reducible]
def register : Register d := ⟨T.home, T.sp⟩

/-- Basic properties: validity of the direction, price benchmark, and
action. All objects supported at the top. -/
structure Ready (dim : ℕ) : Prop where
  direction : d.Valid
  bench : T.home.P.Bench dim
  law : Mark.Law T.mark
  moves (e) : (T.mark e).Translates T.home.P (d.desk.v e)
  top (X) : T.sp d.desk.top X

/-- Validity: in addition, support calculus and fare bounds work as
prescribed by the pricing law. -/
structure Valid (dim : ℕ) : Prop extends T.Ready dim where
  register : T.register.Valid dim (tariff dim)


variable [Module ℚ≥0 d.desk.E]

/-- Criterion for validity: top twists trivial on objects; support separation
and horizontal phase comparison. -/
structure Equipped (dim : ℕ) : Prop extends T.Ready dim where
  v_smul (p : ℚ≥0) (e) : d.desk.v (p • e) = (p : ℝ) • d.desk.v e
  flat (p : ℚ≥0) (X) : Nonempty (X ≅ (T.mark (p • d.desk.top)).obj X)
  apart {e f X} : d.desk.apart e f → T.sp e X → T.sp f X → T.home.P.χ X = 0
  thin {e q} : d.desk.trivialOn e q → SlidesThin law.action T.home.P e q

end Till

class TillLaw : Prop where
  valid {σ : Type} {L : Lab σ} {d : Direction L} [Module ℚ≥0 d.desk.E]
    {T : Till d} {dim : ℕ} : T.Equipped dim → T.Valid dim

end OAI.NumberTheory.Langlands.LatticeModifications
