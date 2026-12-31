module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack

/-!
# Measurements on a packet chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

variable (C : Chart A) (v : FinPlace P)

/-- A local jet. Here ν is the hub chart cut when discussing jets.
Units: raw local length (divide by [K:ℚ] for MS local).
Slope parameter on bands: −log radius. -/
abbrev jet (ν : Digits) (J : Band K.G) (w l u : ℝ) :=
  A.ar.sp v (C.mark ν (J.profile w)) l u

/-- Arrow on full local depth interval, for a transition ν → μ. -/
abbrev project (ν μ : Digits) (l u : ℝ) :=
  ((A.ar.win v).map (C.proj ν μ)).seg l u

/-- Total phase measure log p/e. -/
def paperA (r : Request K P) (v : FinPlace P) : ℝ :=
  (r.phase v).L / (r.phase v).e

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
