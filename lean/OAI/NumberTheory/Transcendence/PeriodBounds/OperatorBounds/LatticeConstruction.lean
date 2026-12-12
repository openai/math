module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureLattice
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Isometries
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureMaps

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

private theorem fire {ι : Type} [Hot] (σ : Kind) (C : PriceSystem ι) : ClosureLaws σ C where
  sup hx hy := (hx.cured.map₂ hy.cured (· ⊔ ·) continuous_sup (fun _ _ h k => h.sup k)).settled
  inf hx hy := (hx.cured.map₂ hy.cured (· ⊓ ·) continuous_inf (fun _ _ h k => h.inf k)).settled
  shift hx s := (hx.cured.map (shift · s) (by fun_prop) (fun _ h => h.shift _)).settled
  move hx g hg := (hx.cured.map (g.enter C hg) (by fun_prop) (fun _ h => h.move g)).settled

private theorem baked {ι : Type} [Hot] {b : ChargeScale ι} {s p} {X : Reg ι}
    {x : Ground (.arch b s p) X} (h : Settled .good x) :
    Lat.Small (W := b.env s p) x := by
  apply closure_minimal _ (isClosed_small (W := b.env s p) (R₀ := X)) h.cured
  intro y hy
  obtain ⟨q,hq,eq⟩ := hy
  exact ⟨q.arch s p, hq.mild, eq⟩

public theorem ClosureTheory.of_prerequisites [Hot] : ClosureTheory where
  closed := fire
  arch := baked
  arch_rep h _ _ := h.mild

end OAI.NumberTheory.Transcendence.PeriodBounds
