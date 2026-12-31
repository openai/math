module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Potential


/-!
# Climbing localized steps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {v : ℝ} {C : R.Bundle}

local notation:max "S" => l.slots.slot v f
local notation:max "T" => C.tensor (l.slots.slot v f)
local notation:max "F" => flag l i f v
local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "gr" => grade l i f v C
local notation:max "cy" => cyl l i f v C
local notation:max "dom" => Steps l f

def Ascent (l : t.Label G) (i : Box L) (f : Profile G) (w k : ℝ) : Prop :=
  ∀ (v : ℝ) (q : Profile G → ℝ) (h : ℝ), 0 ≤ h →
    (∀ z ∈ tsupport f, ∀ᶠ j in Profile.edge (Steps l f) z,
      ∀ c, LowStrike (l.slots.slot v f) (flag l i f v j.2) (flag l i f v j.1)
        ((v-w)*scale z - k) c → q j.2 - q j.1 ≤ h*c) →
    q f ≤ q 0

theorem Desk.estimate [Ambient R] [TiltAPI] (d : Desk l i f) {w k}
    (a : Ascent l i f w k) : Estimate l i f v C w k := by
  intro X Y Z h small nonneg rb g hg n loc
  by_cases rx : (T).Rational X
  swap
  · rw [Bundle.d_eq_bot.mpr rx]
    exact bot_le
  let s : Test l i f v C X Y Z h := ⟨d, nonneg, fun z hz => (rb z hz).1, small⟩
  refine s.conclude rx g (n+k) (fun ε hε => a v _ h nonneg (fun z hz => ?_))
  obtain ⟨_,le,ry,rz⟩ := rb z hz
  obtain ⟨_,hm,M⟩ := Margin.interval le ry rz (loc z hz) (show 0 < ε/3 by positivity)
  filter_upwards [s.edge rx (n+k) hg hz hε hm M] with _ u c low
  apply u c (.inr _)
  convert low using 1
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
