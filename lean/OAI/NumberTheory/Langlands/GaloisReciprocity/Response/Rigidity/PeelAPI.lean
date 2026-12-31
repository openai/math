module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI

/-!
# Peeling across a family of comparison scenes

Joint low dictionary response agrees across scenes. In comparison scenes, one
marker is calibrated in the limit, with corresponding low/high opposition.
If the pitch markers yielding such comparisons span, calibration holds for
every marker (low orientation). Interface; proof in companion files.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology
open OAI.Probability.Langlands.Cov OAI.NumberTheory.Langlands.GaloisReciprocity.Response

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity

open Probability.Langlands

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : Type} [MetricSpace X] {p : X} {b : Bath ι p}
  {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The full joint response agrees, in one layout and dictionary basis.
The layout and basis may depend on the comparison. -/
def Common (g : Graph b M)
    {Y : Type} [MetricSpace Y] {q : Y} {c : Bath ι q} (h : Graph c M) : Prop :=
  ∃ (r : ℕ) (v : Module.Basis (Fin r) ℂ M) (x : Fin r → Vec ι),
    LinearIndependent ℂ x ∧ ∀ P,
      (g.ep v x).busemann p (b.pt P) = (h.ep v x).busemann q (c.pt P)

structure Comparison (g : Graph b M) where
  Y : Type
  [metric : MetricSpace Y]
  [complete : CompleteSpace Y]
  [cat : CAT0 Y]
  q : Y
  (bath bath' : Bath ι q)
  lo : Graph bath M
  hi : Graph bath' M
  dual : lo.Dual hi
  common : Common g lo

attribute [instance] Comparison.metric Comparison.complete Comparison.cat

def Transfers (g : Graph b M) (v : M) : Prop :=
  ∃ S : ℕ → Comparison g, ∀ x : Vec ι, x ≠ 0 →
    Tendsto (fun n => ((S n).lo.line v x).tpair ((S n).hi.line v x) (S n).q) atTop (𝓝 (-1)) ∧
    ∀ e : Vec ι, ‖e‖ = 1 → ∀ H, (H = Herm.square e ∨ H = -Herm.square e) →
      Tendsto (fun n => ((S n).lo.line v x).tpair ((S n).bath.plus H) (S n).q) atTop
        (𝓝 (⟪Herm.square x, H⟫_ℝ / (1 + ‖x‖ ^ 2)))

end

class Peel : Prop where
  calibrated {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Type} [MetricSpace X] {p : X} {b : Bath ι p}
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [CompleteSpace X] [CAT0 X] [FiniteDimensional ℂ M] (g : Graph b M)
    (hdim : Module.finrank ℂ M ≤ Fintype.card ι)
    (hspan : Submodule.span ℂ {v | ‖v‖ = 1 ∧ Transfers g v} = ⊤)
    (v : M) (hv : ‖v‖ = 1) : g.Calibrated v

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Rigidity
