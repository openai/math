module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst

/-!
# Seed clock for one stage

Here is the elementary input for reproducing a clock along records,
shared by unary and power recovery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

open Forms

variable {k W : Type} [CommRing k] {P : Pool W}
  {M N : Type} {m : M → Model k P} {n : N → Model k P}

/-- Clock on the chart with support properties. No support condition
directly on the mask. -/
structure ClockSeed (B : Stage m) where
  clock : Clock B.Chart
  row : P.I
  gate (p : ℕ) : ∃ I, row ∉ I ∧ clock.r p ∈ B.word I
  detector (p q : ℕ) : p ≠ q → ∃ I,
    ∀ e, Thin e → ∃ w ∈ B.word I, ∃ z, (∀ n, z n ∈ B.word I) ∧
      Detects clock.mask (clock.r p) (clock.r q) e w z

namespace ClockSeed

variable {B : Stage m} (C : B.ClockSeed) {A : Stage n}

/-- Clock at a record. -/
def atRecord (u : A.Subst B) (r : u.Record) : Clock A.Chart :=
  C.clock.map (u.map r).toRingHom

theorem atRecord_r (u : A.Subst B) (r : u.Record) (p) :
    (C.atRecord u r).r p = u.map r (C.clock.r p) := rfl

/-- Power and cross-list packing requirements for clock comparison. -/
structure Packs (u v : A.Subst B) : Prop where
  powers (r : u.Record) {I} (hi : r C.row ∉ I) {b} (hb : b ∈ A.word I) :
    (C.atRecord u r).mask.Packable (fun n : ℕ => b ^ n)
  cross (r : u.Record) (t : v.Record)
    (z : ℕ → B.Chart) {I} (hi : r C.row ∉ I) (hz : ∀ n, v.map t (z n) ∈ A.word I) :
    (C.atRecord u r).mask.Packable (fun n => v.map t (z n))

end ClockSeed
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage
