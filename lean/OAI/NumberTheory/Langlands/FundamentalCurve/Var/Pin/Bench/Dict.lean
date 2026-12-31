module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Branch

/-!
Transport of benches.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin.Bench

variable {L A : Type} [CompleteLattice L] [Ranked L] [CompleteLattice A] [Ranked A]
variable {b : Bench L} {c : Bench A} {f : L ≃o A}

structure Dict (b : Bench L) (c : Bench A) (f : L ≃o A) : Prop where
  rank : ∀ x, rk (f x) = rk x
  reg : ∀ x, c.reg (f x) ↔ b.reg x
  h : ∀ x, c.h (f x) = b.h x
  v : ∀ x, c.v (f x) = b.v x

namespace Dict

variable (e : Dict b c f)

include e

lemma profit {d : L → ℝ} {g : A → ℝ} (hg : ∀ x, g (f x) = d x) (t) :
    rawProfit c.reg g t = rawProfit b.reg d t := by
  let k : Subtype b.reg ≃ Subtype c.reg :=
    Equiv.subtypeEquiv f.toEquiv (fun x => (e.reg x).symm)
  unfold rawProfit
  rw [← k.iSup_comp]
  refine iSup_congr fun x => ?_
  change g (f _) - t * rk (f _) = _
  rw [hg, e.rank]

lemma fuel_eq {d : L → ℝ} {g : A → ℝ} (hg : ∀ x, g (f x) = d x) :
    fuel c.reg g = fuel b.reg d := by
  simp_rw [fuel, fuelKernel, e.profit hg]
  rw [← map_top f, e.rank, hg]

lemma w : c.w = b.w := e.fuel_eq e.v

lemma pin (T V C) : c.pin T (f V) (f C) = b.pin T V C := by
  simp [Bench.pin, e.h, rdist_eq, ← map_inf, ← map_sup, e.rank]

lemma residual (B C) : c.residual B (f C) = b.residual B C := by
  have ht (x) : c.tilt B (f C) (f x) = b.tilt B C x := by
    unfold tilt
    rw [← map_inf, ← map_top f, e.rank, e.rank, e.rank, e.rank, e.v]
  rw [Bench.residual, Bench.residual, e.profit ht, e.fuel_eq ht]

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Bench.Dict
