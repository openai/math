module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Signal.Range

/-!
# XP account

Inline kit to combine split, unilateral signals and moves, toward
scalar transport with `Terminus`. `salary` and the slot side S and
poses are public data; the proof-only side T of a split is supplied.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type}
variable {σ : Theme I} {τ : Theme J}
variable {U : UFrame I} {V : UFrame J}

open XP Stereo

variable {x : Years K σ} {y : Years K τ}

/-- Canonical XP wage on joint chamber, fee cut is peel of high unary salad. -/
def salary (t : Narrow x) (U : UFrame I) (F : Face) (m : σ.Records)
    (S : Finset ℕ) (pose : Qty → ℚ → Prop) (r : Recipe U (x.lamp m) Z) :
    Wage U (x.lamp m) Z :=
  (light t U F m).axis.wage S pose r

structure Account (t : Narrow x) (U : UFrame I) (F : Face) (m : σ.Records)
    (S T : Finset ℕ) (pose : Qty → ℚ → Prop) : Prop where
  split : Split (x.harbor U F m) S T
  start : ∃ k, Signal t U F m S k ∧ ∀ q b, pose q b → opening F S k q b

variable {t : Narrow x} {F : Face} {m : σ.Records}
variable {S T : Finset ℕ} {pose : Qty → ℚ → Prop}
variable (a : Account t U F m S T pose)

namespace Account
include a

theorem eligible : (light t U F m).axis.Eligible S pose := by
  obtain ⟨_,sx,f⟩ := a.start
  exact sx.eligible_on f


variable (X : Geo (x.harbor U F m))
variable (r : Recipe U (x.lamp m) Z)

include X

theorem circulates {twin : Twin} (ad : Adapted twin S T) {wide : Qty → Prop}
    (h : ∀ q b, pose q b → wide q) :
    Circulates (x.harbor U F m) twin wide (salary t U F m S pose r) :=
  a.eligible.circulates a.split ad h X r

theorem lens {b : U.Branch V} {k : Calendar x b y} {n : τ.Records}
    {plug : (k.harbor F m n).Plugged}
    (G : Bridge (Bight.lens plug))
    (sp : Spans (x.harbor U F m)) (st : k.Stable)
    {u : Narrow y} (d : Account u V F n S T pose)
    (tw : Twinkles k (F.onSlots S) t u m n)
    (s : Recipe V (y.lamp n) Z) :
    Tied (Bight.lens plug) (salary t U F m S pose r) (salary u V F n S pose s) := by
  obtain ⟨_,sx,f⟩ := a.start
  obtain ⟨_,sy,f'⟩ := d.start
  exact Monochrome.tied G a.split d.split a.eligible d.eligible
    (relay_lens a.split sp plug) (sx.lens f sy f' plug st tw) X r s

theorem rise {H : Face} {n : σ.Records}
    (G : Bridge (Bight.rise x U F m H n))
    (c : Collars x U m n) (d : Account t U H n S T pose)
    (al : ∀ᶠ i in U.f, (t i).Aligns (F.onSlots S) (m i) (n i))
    (s : Recipe U (x.lamp n) Z) :
    Tied (Bight.rise x U F m H n)
      (salary t U F m S pose r) (salary t U H n S pose s) := by
  obtain ⟨_,sx,f⟩ := a.start
  obtain ⟨_,sy,f'⟩ := d.start
  exact Monochrome.tied G a.split d.split a.eligible d.eligible
    (relay_rise a.split c.climbs) (sx.rise f sy f' a.split c al) X r s

end Account

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
