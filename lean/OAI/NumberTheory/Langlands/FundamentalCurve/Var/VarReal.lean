module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Carrier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Focus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pair

/-!
# Real energy chart of the carrier

The real frame can be any linear map from `ι→ℝ` to probes. The chart's
energy theorem will hold for full frames. Only block 0 of tests enters.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Matrix.Norms.Elementwise
open Entangle

def ModeAlg.kappa (M : ModeAlg) (b : Fin 2) : ℝ := if b = 0 then M.a⁻¹ else 1

namespace Stage

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C] [Measured C]
variable (S : Stage M N C)
variable {ι σ : Type} [Fintype ι] [Fintype σ]
variable {w : Ctx Noise} {E : N}

/-- Raw Euler form on projected tests. -/
def chargeForm (r : Roster w E σ)
    (p : (ι → ℝ) →ₗ[ℝ] M.Probe w.pos) : Form (Test ι) :=
  ⟨fun X Y => S.euler r (M.focus p X) (M.focus p Y), {
    sym := fun X Y => by simp [euler, M.cost_comm]
    add := fun X Y Z => by
      simp only [euler, map_add, ← M.costPairing_apply, LinearMap.add_apply, mul_add,
        Finset.sum_add_distrib]
    smul := by
      intro a x y
      simp only [euler, map_smul, ← M.costPairing_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  }⟩

lemma chargeForm_apply (r : Roster w E σ)
    (p : (ι → ℝ) →ₗ[ℝ] M.Probe w.pos) (X Y : Test ι) :
    S.chargeForm r p X Y = S.euler r (M.focus p X) (M.focus p Y) := rfl

variable [Abel N] [Measured N] [LengthComplete C]
variable (hl : S.Laws)
variable {r : Roster w E σ} {Z : C}
variable (s : S.CutIn r Z) (p : (ι → ℝ) →ₗ[ℝ] M.Probe w.pos)

/-- Real chart focused on probe family `p`, using block A. -/
def chart (hl : S.Laws) (s : S.CutIn r Z)
    (p : (ι → ℝ) →ₗ[ℝ] M.Probe w.pos) :
    Chart (Sb Z) ι where
  reg u := S.Regular w E (s.inc.push u)
  deg u := (M.eval (S.g w E (s.inc.push u))).comp (M.focus p)
  reg_bot := by simpa using hl.regular_bot w E
  reg_top := by simpa [Mor.push_top, s.range] using hl.regular_carrier r
  reg_sup h k := by simpa [Mor.push_sup] using hl.regular_sup h k
  reg_inf h k := by simpa [s.monic.push_inf] using hl.regular_inf h k
  deg_bot := LinearMap.ext fun _ => by
    change S.d _ _ = 0
    rw [Mor.push_bot, hl.d_bot]
  deg_sym := by intros; simp
  bounded _ hX := ⟨0, fun _ hu => hl.semistable hu (M.psd_focus p hX)⟩
  supermod _ hX _ _ hu hv := by
    simp only [Mor.push_sup, s.monic.push_inf]
    exact hl.supermod hu hv (M.psd_focus p hX)

lemma chart_reg (u : Sb Z) :
    (S.chart hl s p).reg u ↔ S.Regular w E (s.inc.push u) := Iff.rfl

lemma chart_deg (u : Sb Z) (X : Test ι) :
    (S.chart hl s p).deg u X = S.d (M.focus p X) (s.inc.push u) := rfl

lemma closed_chart (hp : M.Full p) : (S.chart hl s p).Closed := by
  intro X hX
  obtain ⟨D,h⟩ := hl.model (w := w) (E := E) (hp.pd_focus hX)
  have he {a} (ha : S.Regular w E a) : D a = S.d (M.focus p X) a := by
    rw [h, extended, ite_eq_left ha]
  have ht : D (S.carrier r) ≠ ⊥ := by
    rw [he (hl.regular_carrier r)]
    exact EReal.coe_ne_bot _
  refine ⟨s.grade D ht, fun hu => he hu, fun {u} hu => ?_⟩
  change D (s.inc.push u) = ⊥
  rw [h, extended, ite_eq_right ((chart_reg S hl s p u).not.mp hu)]

/-- AX property in every full frame. -/
def RealAX (hl : S.Laws) : Prop :=
  ∀ {ι σ : Type} [Fintype ι] [Fintype σ]
    {w E} (r : Roster w E σ), r.Split →
    ∀ {Z : C} (s : S.CutIn r Z)
      (p : (ι → ℝ) →ₗ[ℝ] M.Probe w.pos), M.Full p →
      AX (S.chart hl s p) M.kappa (S.chargeForm r p)

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
