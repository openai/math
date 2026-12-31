module

public import OAI.NumberTheory.Langlands.CubeGap
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Cabin

/-! Interface to fees through apertures. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter
open scoped Topology

variable [Serre.Available.{0}] {I : Type} {g : PIT.Fog I} {d : Dial g}
variable {A : Type}

open scoped ENNReal

variable [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}

/-- Instance of a cabin accompanied by aperture panels. -/
structure Chamber (s : Scope μ Ω) (d : Dial g) where
  Y : g.world
  cabin : Cabin A d Y
  high : ℚ → (t : s.R.T) → s.R.M t → Sb Y
  low : ℚ → (t : s.R.T) → s.R.M t → Sb Y

namespace Chamber

variable {s : Scope μ Ω} (a z : Chamber s d)

abbrev prism := a.cabin.prism

abbrev hi (j : ℚ) (k : s.R.Pick) (t) := a.high j t (k t)
abbrev lo (j : ℚ) (k : s.R.Pick) (t) := a.low j t (k t)

structure Lit (c : Clock) (j : ℚ) : Prop where
  iso : a.cabin.icon.IsIso
  fenced : a.prism.Fenced μ j
  horn : ∃ H ≥ 0, ∀ᶠ t in s.R.U.f, ∀ m,
    a.cabin.Horn c j (s.cell m) t.1 H (a.high j t m) (a.low j t m)

end Chamber

/-- Almost containment at a picker. -/
def Covers (s : Scope μ Ω) (k : s.R.Pick) {X : g.world}
    (A B : s.R.T → Sb X) : Prop :=
  Tendsto (fun t => g.ν ((A t).defect (B t)) / ENNReal.ofReal (μ (s.mask k t))) s.R.U.f (𝓝 0)

namespace Chamber

variable {s : Scope μ Ω} (a z : Chamber s d)

structure Sends (j : ℚ) (f : Mor a.Y z.Y) : Prop where
  base : f.push a.cabin.top ≤ z.cabin.top
  high (k : s.R.Pick) : Covers s k (fun t => f.push (a.hi j k t)) (z.hi j k)
  low (k : s.R.Pick) : Covers s k (fun t => f.push (a.lo j k t)) (z.lo j k)

def Fills {ι : Type} [Fintype ι] (a : ι → Chamber s d) (z : Chamber s d)
    (j : ℚ) (k : s.R.Pick) (f : ∀ i, Mor (a i).Y z.Y) : Prop :=
  Covers s k (z.hi j k)
    (fun t => z.lo j k t ⊔ Finset.univ.sup (fun i => (f i).push ((a i).hi j k t)))

end Chamber

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
