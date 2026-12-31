module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Policy
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Axis

/-!
# Funding a width-yaw ray

Axis supply for a unary schedule. In concrete applications, chip buttons
are Era-backed tenants and step payment uses Twined earns.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT

variable {I D : Type} [AddCommGroup D] [Module ℚ D] {M : Machine I}

/-- Ray with exact nominal yearly width. -/
def rate (x : Qty) (a : D) : ℚ →+ Entry I D where
  toFun r := ⟨r • x, fun _ => r • x, r • a⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp [add_smul, add_mul]

variable (w : Wharf M) (t : Teller M D) (dim : ℕ)

/-- Finance at a ray using a given forge. "Early" (chip batches before the
gate) is asked as well, for this needs to underwrite launches for raising. -/
structure Funds (x : Qty) (a : D) (p : Forge M) : Prop where
  steps : p.n = dim
  axis : p.Axis w.st (rate x a)
  stocks : p.Stocks w.st w.guard
  early : p.Early w.st
  honors : p.Honors w.st (rate x a) (fun r => (t.schedule.orders w.st).motion (rate x a r))

open Supply Wall

variable {R : Roster} {S : Wall.Shape R}
variable (Q : Counter S w.st.F)

/-- Can finance at every live ray. -/
def Credit (t : Teller M Q.Yaw) : Prop :=
  ∀ x a, Q.ledger.live x a → ∃ p, t.Funds w dim x a p

section

/-- Single-mode prediction criterion: the installed mixer of buttons (one
wreath per axis) qualifies the tuple for the schedule. This is tested on
`StepOp` tuples, not motions. -/
def Forecast (x : Qty) (a : D) (p : Forge M) :=
  ∃ z : ∀ i, p.net.mode i, (∀ i m, p.net.select i m = z i) ∧
    ∀ A, Forge.Reserve w.st A →
      Forge.Slow w.st.U fun k =>
        ∀ r : ℚ, 0 < r →
          ∀ {Y : Fin (p.n + 1) → I → Tokens} {E : Battery M}
            (f : ∀ j, StepOp (Y j) E),
            Schedule.SetUp w.st (rate x a r) Y E →
            p.Runs w.st A k z r f →
            t.schedule.admits (rate x a r) f

variable {w t}

theorem Forecast.honors {x a p} (h : t.Forecast w x a p) :
    p.Honors w.st (rate x a) (fun r => (t.schedule.orders w.st).motion (rate x a r)) := by
  obtain ⟨z,hz,win⟩ := h
  intro A hA
  obtain ⟨cap,hcap,h⟩ := win A hA
  refine ⟨cap,hcap, ?_⟩
  intro k kg kb r hr q hq
  obtain ⟨Y,rad,prep,hq⟩ := hq
  obtain ⟨f,hf,-,run⟩ := hq z
  refine ⟨q, ⟨Y, rad, prep, f, ?_, h k kg kb r hr f prep run⟩, Filter.Eventually.of_forall fun _ => rfl⟩
  apply hf.mono
  intro i hi a b e
  obtain ⟨he,hh⟩ := hi a b e
  exact ⟨he,fun m => hh m (hz i m)⟩

end

theorem Funds.backs {w : Wharf M} (Q : Counter S w.st.F)
    (o : Office M Q.Yaw) {t : Teller M Q.Yaw} {dim : ℕ}
    {x a p} (h : t.Funds w dim x a p) :
    p.Backs (rate x a) (t.edict w Q o) := by
  refine ⟨h.axis, fun A hA => ?_⟩
  obtain ⟨m,hm,win⟩ := h.honors A hA
  refine ⟨m,hm, fun k kg kb r hr q hq => ?_⟩
  exact (motion_iff ..).mpr (.inr (.inl (win k kg kb r hr q hq)))

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
