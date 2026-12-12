module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Growth
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology

/-- A family of temperatures λ (here `t`), archimedean prices, and hub
directions, as the large parameter goes to infinity along an ultrafilter.
We distinguish `eps` (typically the inverse square root of the replication
parameter) from the temperature, which may be even smaller. -/
structure Env (ι : Type) extends Pace ι where
  t : ι → ℝ
  price : ∀ i, ThermalPrice.Thermal (t i)
  side : ι → Side
  t_le (i) : t i ≤ eps i

variable {ι : Type}

namespace Env

variable (W : Env ι)

lemma t_pos (i) : 0 < W.t i := (W.price i).tpos

lemma t_zero : Tendsto W.t W.U (𝓝 0) :=
  squeeze_zero (fun i => (W.t_pos i).le) W.t_le W.eps_zero

/-- Reflect the hub direction. -/
@[implicit_reducible]
def opp : Env ι := { W with side i := (W.side i).flip }

@[simp] lemma opp_opp : W.opp.opp = W := by simp [opp]
