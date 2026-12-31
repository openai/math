module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Portals
public import OAI.NumberTheory.Langlands.Tilt.Kummer

/-!
# Hermite input

Precision is asymptotic, so can ask for a valid streak even for a run
with some small ticks. There are no analytic estimates in those ticks;
we can simply take all the matrices zero there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands

variable {r : Run}

local notation "C♭" => Tilt r.P.p (Cp r.P.p)

structure Portal.Aligns (p : Portal r) (z : C♭) : Prop where
  analytic (i a) : (p.d i).T.TiltFn (fun x => (p.d i).y x a)
  depth : Depth r.P.p z (1 / r.P.ram)
  fixed (σ) : r.P.base.galMap σ • z.sharp = z.sharp
  center (i a) : ‖(p.d i).y (p.tr i).c a ^ r.P.Q‖ = ‖a‖
  terminal : ∃ K : ℕ, ∀ (i : ℕ) (x : p.Ends i) (l : ℕ), l + K ≤ (r.dial i).depth →
    Deep r.P.p ((p.d i).y x.val z - r.P.base.galMap (p.st i x) • z) (r.P.p ^ l)

def StreakAPI : Prop :=
  ∀ {r : Run} (p : Portal r) z, p.Aligns z →
    ∃ s : Streak p, s.Valid ∧ ∀ i x,
      (r.P.p : ℤ_[r.P.p]) ^ r.n i ∣
        s.u i x - Tilt.kummer z (r.P.base.galMap (p.st i x))

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
