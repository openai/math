module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Acting
public import OAI.NumberTheory.Langlands.Base.Sector

/-! # A realization of a meter script in a sky -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

abbrev Base.sectors (B : Base) {p : Nat.Primes} (ω : (B.prime p).Eval) :
    Meters.Sectors :=
  fun F => B.sector p ω F

namespace ArithmeticIntersections.Sky

open EN ArithmeticIntersections.Meters
variable {K : LabelKit}

/-- Samples on whole primes and shots in generic geometry. -/
structure Screen (B : Base) (N : Sky K B.R) (S : Script K) where
  sample {p : Nat.Primes} (i : S.samples.Name p) :
    State (N.loc (B.prime p)) (S.samples.lab i)
  shot (i : S.shots.Name) : State N.gen (S.shots.lab i)

namespace Screen

variable {B : Base} {N : Sky K B.R} {S : Script K} (M : Screen B N S)

def prime (p : Nat.Primes) : Acting S p (State (N.loc (B.prime p))) where
  sample := M.sample
  shot i t := N.sun _ (dilate t (M.shot i))

def eval {p : Nat.Primes} (ω : (B.prime p).Eval) : Acting S p (State (N.fiber ω)) where
  sample i := N.eval ω (M.sample i)
  shot i t := N.fiberSun ω (dilate t (M.shot i))

/-- The measurements on a set of primes. -/
structure Valid (E : Set Nat.Primes) (r : Lab K → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  rate_eq (A) : N.gen.rate A = m * r A
  reg {p} (hp : p ∈ E) (i : S.samples.Name p) : N.reg (M.sample i)
  height (i : S.shots.Name) (b : ℝ) (hb : b ∈ S.shots.budget i) :
    N.height (M.shot i) ≤ (m*b : ℝ)
  correct {p} (hp : p ∈ E) (ω : (B.prime p).Eval) :
    (M.eval ω).stage.Correct (fun _ => dist) (B.sectors ω) r m

end Screen
end ArithmeticIntersections.Sky
end OAI.NumberTheory.Langlands
