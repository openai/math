module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.WidthDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise

/-!
# Adjusting the hardware knob

Certain geometry
(in particular for prescribing color requests) is already available
*before* choosing the knob value. We check it stays the same under
literally just updating the knob value.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.KnobAdjust

variable {F : Type} [Field F] [NumberField F] (δ : {x : ℝ // 0 < x})

abbrev adjust (S : FieldSetup F) : FieldSetup F :=
  { S with aux := { S.aux with knob := δ } }

variable {S : FieldSetup F} {p : Nat.Primes}

abbrev scope (l : S.Scope p) : (adjust δ S).Scope p :=
  ⟨l.v, l.τ, l.norm, l.large, l.level, l.discF, l.discE, l.cap_ok⟩

abbrev gallery (a : S.QuakeShape) : (adjust δ S).QuakeShape :=
  ⟨a.order, a.step, a.rank_one, a.nodup, a.mem⟩

abbrev rise {l : S.Scope p} {I : Type} (g : Rise l I) : Rise (scope δ l) I :=
  ⟨fun i => gallery δ (g.y i), g.neutral⟩

section Shape

theorem profile (a : S.QuakeShape) :
    (gallery δ a).profile = a.profile := rfl

theorem ground (l : S.Scope p) : (scope δ l).ground = l.ground := rfl

variable {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] (g : Rise l I)

theorem shape : (rise δ g).shape = g.shape := rfl

theorem panel : (rise δ g).panel = g.panel := rfl

end Shape

section Colors

variable (S)

theorem dim : (adjust δ S).clock.dim = S.clock.dim := rfl

variable {S}

/-- Keep all the clock coordinates when changing knob.
Use the two kinds of jump separately to avoid transports. -/
abbrev color (t : S.clock.Color) : (adjust δ S).clock.Color
  | ⟨.inl i, j⟩ => t ⟨.inl i, j⟩
  | ⟨.inr i, j⟩ => t ⟨.inr i, j⟩

theorem price (t : S.clock.Color) :
    (adjust δ S).clock.span ((adjust δ S).clock.len (color δ t)) =
      S.clock.span (S.clock.len t) := by
  funext i
  cases i <;> rfl

theorem signed (x : S.clock.Panel → ℝ) : (adjust δ S).clock.signed x = S.clock.signed x := by
  funext i
  cases i <;> rfl

theorem strict {O : List S.Leg} {t : S.clock.Color} (h : S.clock.Strict O t) :
    (adjust δ S).clock.Strict O (color δ t) := by
  refine ⟨⟨?_, h.basic.band_lt, h.basic.aux⟩, h.pairwise⟩
  intro i
  cases i with
  | inl i => exact h.basic.mono (.inl i)
  | inr i => exact h.basic.mono (.inr i)

theorem spread (x : ℝ) (t : S.clock.Color) :
    (adjust δ S).clock.Spread x (color δ t) ↔ S.clock.Spread x t := Iff.rfl

variable (S)

theorem native {q : ℕ} {O : List S.Leg} {w : S.clock.Panel → ℝ}
    (h : S.clock.Native q O w) : (adjust δ S).clock.Native q O w :=
  ⟨h.pos, h.pairwise, h.ratio⟩

end Colors

section Plaques

/-- Actually the level can be fixed even before choosing auxiliaries. -/
theorem level (aux : PanelData) : ({ S with aux := aux } : FieldSetup F).b = S.b := rfl

theorem action (l : S.Scope p) : (scope δ l).action = l.action := rfl

theorem geometry (l : S.Scope p) : (scope δ l).geometry = l.geometry := rfl

theorem setting (l : S.Scope p) (I : Type) [Fintype I] [DecidableEq I] :
    (scope δ l).setting I = l.setting I := rfl

end Plaques

end OAI.NumberTheory.Langlands.LatticeModifications.KnobAdjust
