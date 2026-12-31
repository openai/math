module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart

/-!
# Charts theorem

Compression from an entropy tile calibrated on single-label slots
provides packet charts. Eventual capacity bound is exact at any fixed
remaining width, with threshold depending on the test but uniform in
charts and sources satisfying the pricing hypothesis.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick Filter

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

def Chart.Pays (C : Chart A) (ν : Digits) (H d T w : ℝ) (J : Band K.G) (err ε : ℝ) : Prop :=
  ∃ U, -A.ar.d (C.row ν) U +
    ((d * rk U + T * (rk (U ⊔ C.mark ν (J.profile w)) - rk U) : ℝ) : EReal) ≤
    (K.d * (H * cost w J + d * mass w J + err + ε) : ℝ)

def Capacity (c B : ℝ) : Prop :=
  ∀ {K P : GField} {r : Request K P} {H d T w : ℝ} {J : Band K.G} {err ε : ℝ},
    0 ≤ H → 0 ≤ d → 0 ≤ T → 0 < w → r.world.Short J →
    r.budget B H d T w J err → 0 < ε →
    ∀ᶠ D in atTop, ∀ {s : Press r} {Ω : Type} {A : Source s Ω D}
      {l : Panel.Law Ω} {C : Chart A} {ν : Digits},
      s.Price c → A.Good l → C.Law → FitsCut D ν → rest D ν = H →
      C.Pays ν H d T w J err ε

class ChartAPI : Prop where
  chart {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
    {A : Source s Ω D} {l : Panel.Law Ω} : A.Good l → ∃ C : Chart A, C.Law
  capacity {c : ℝ} : 1 ≤ c → ∃ B ≥ 1, Capacity c B

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
