module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

/-!
# Bare engine station

Unscaled lamps of depth zero: on all marked swarms, raw values bounded.
Bare valuation has ratio cuts top and bot up to subtle errors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I : Type} {M : Machine I}

namespace Bare

structure Dock (s : Station I) (p : Lamps M) : Prop where
  aboard : Aboard s p
  depth (i) (X) : (p i).τ.app X = 0
  factor (i) : (p i).factor = 1

structure Ready (s : Station I) (v : Viewer M) : Prop where
  fluent : (bareOffice s.F v).Fluent s (bareHead s.F)
  room (p) : Valuable s (bareHead s.F) p →
    Both s ((bareOffice s.F v).room p false) (fun _ => ⊤) ∧
    Both s ((bareOffice s.F v).room p true) (fun _ => ⊥)
  motion {n : ℕ} {Y : Fin n → I → Tokens} {E : Battery M} {fee : Entry I Idle}
      (f : ∀ j, StepOp (Y j) E) :
    Schedule.SetUp s fee Y E → Quiet s Y →
    (∀ x, s.F.White x →
      OrdKS s x (fun _ => (⊤ : Plate v.lamp)) (fun _ => ⊥) f) →
    RunsFee s s.Open (bareOffice s.F v).duo (bareHead s.F) fee.width fee.yaw
      (fun j => Op.ofStep (f j))

class Hand : Prop where
  bounded {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} :
    Dock s p → ∀ {x a}, Swarm s x a →
      ∃ c, ∀ᶠ i in s.U.f, len _ (glow p a i) ≤ c
  ready {I : Type} {M : Machine I} {s : Station I} {v : Viewer M} :
    Dock s v.lamp → Ready s v

end Bare

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
