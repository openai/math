module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.GlobeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quorum
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.ByIntegral
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-! Globe average and reframing. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
open MGL Wall _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) (B : Type) [Fintype B] [DecidableEq B]

local notation "G" => l.geometry.pi B
local notation "D" => B → AutoSpace S.n F

public abbrev jointAct : MulAction (B → l.J)ᵐᵒᵖ D :=
  (l.setting B).action

attribute [local instance] action jointAct

public lemma joint_ok [HaveLocale] : (G).OK := l.geometry_OK.pi B

public lemma urban_ok [HaveLocale] : (G).Sandwich (l.setting B).plaques :=
  (l.joint_ok B).matches.sandwich

/-- The ordinary globe, on Borel plaques. -/
public abbrev urban : l.Globe B where
  plaques := (l.setting B).plaques
  sandwich := l.urban_ok B
  «trace» := l.trace B
  trace_apply := l.trace_apply B

public lemma urban_trace : (l.urban B).trace = l.trace B := rfl

variable {l B} [HaveLocale]

namespace Globe

@[expose] public def ofSlotPlaques (P : l.SlotPlaques B)
    (h : (G).Sandwich P) : l.Globe B :=
  letI := (l.joint_ok B).prob
  letI : MeasurableSpace (SlotPlaques.setting l B P).D := inferInstanceAs (MeasurableSpace D)
  have hv := Setting.byIntegral_exists («D» := SlotPlaques.setting l B P) (G).μ h.mass
  { plaques := P
    sandwich := h
    «trace» := hv.choose
    trace_apply := hv.choose_spec }

public lemma plaques_ofSlotPlaques (P : l.SlotPlaques B) (h) :
    (ofSlotPlaques P h).plaques = P := rfl

variable (g : l.Globe B)

private abbrev ms : MeasurableSpace g.setting.D := inferInstanceAs (MeasurableSpace D)
attribute [local instance] ms

private lemma byIntegral : Setting.ByIntegral («D» := g.setting) (G).μ g.trace :=
  g.trace_apply

public lemma average : g.setting.Average g.trace :=
  letI := (l.joint_ok B).prob
  g.byIntegral.average g.sandwich.mass (l.joint_ok B).smul_measure

public lemma integrable_diagram (f : LocallyConstant g.setting.Stone ℝ) :
    Integrable (fun d => f (g.plaques.diagram d)) (G).μ :=
  letI := (l.joint_ok B).prob
  Setting.integrable_diagram («D» := g.setting) _ g.sandwich.mass _

public lemma trace_amount (s : Set D) (hs : s ∈ g.plaques.large)
    (f : LocallyConstant g.setting.Stone ℝ)
    (hf : ∀ d, f (g.plaques.diagram d) = s.indicator (fun _ => 1) d) :
    g.trace f = g.plaques.μ s :=
  letI := (l.joint_ok B).prob
  g.byIntegral.amount g.sandwich.mass hs f hf

public lemma weight_eq (r) :
    g.setting.weight g.trace r = (G).μ.real r.S / (G).vol.real ↑r.K := by
  have := (l.joint_ok B).prob
  refine (g.byIntegral.weight g.sandwich.mass r).trans ?_
  exact congrArg (· / _) (g.sandwich.mass _)

open MulOpposite in
public lemma diagram_view (d : D) (j v) :
    g.plaques.diagram ((G).view d (1, j, v)) = op j • g.plaques.diagram d := by
  rw [← g.plaques.diagram_smul, Plaque.Geo.view, (l.joint_ok B).shift_one]
  apply Subtype.ext
  funext s
  simp only [Plaques.diagram, Plaques.profile]
  exact decide_eq_decide.mpr (Set.ext_iff.mp (g.sandwich.invariant s.property v) _)

end Globe
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
