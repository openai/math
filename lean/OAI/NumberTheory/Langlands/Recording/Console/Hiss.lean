module

public import OAI.NumberTheory.Langlands.Recording.Console.Play.Rules
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Budgets for small-input arguments. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

open Filter Topology

/-- Any small constant can be achieved by asking for a sufficiently small positive. -/
theorem hushed {f : ℝ → ℝ} {ε : ℝ} (he : 0 < ε)
    (c : Continuous f) (o : f 0 = 0) : ∃ δ > 0, f δ ≤ ε :=
  ((eventually_mem_nhdsWithin.and
    ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.eventually
      (ge_mem_nhds (by rw [o]; exact he))))).exists

theorem attenuate {ε : ℝ} (he : 0 < ε) (c : ℝ) : ∃ δ > 0, c * δ ≤ ε :=
  hushed he (f := (c * ·)) (by fun_prop) (by simp)

theorem thin_enough {ε : ℝ} (he : 0 < ε) (L : ℝ) :
    ∃ n : ℕ, 0 < n ∧ L * √(1 / n) ≤ ε := by
  have t : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact ((eventually_gt_atTop 0).and ((t.sqrt.const_mul L).eventually
    (ge_mem_nhds (by simpa using he)))).exists

namespace Play

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable [Abel C] [Measured C] [TensorMeasured C] [QLinear C]
    {m : Motion I C} {L δ : ℝ}
    {A : Room I C} (z : Play m L δ A)
include z

omit [TensorMeasured C] [QLinear C] in
theorem support {f : A.End} {e : ℝ} (p : 0 ≤ e) (h : A.Small f e) : m.shear _ f ≤ L * √e :=
  z.good.support _ _ _ p z.pos h

omit [TensorMeasured C] [QLinear C] in
theorem perturb (f g : A.End) {a b : ℝ} (ha : m.shear _ g ≤ a) (hb : m.shear _ (f - g) ≤ b) :
    m.shear _ f ≤ a + b :=
  (add_sub_cancel g f ▸ (z.add ..).trans (add_le_add ha hb))

theorem pay {f g : A.End} {a b : ℝ} (ha : m.shear _ f ≤ a) (hb : m.shear _ g ≤ b) :
    m.shear _ (f ≫ₛ g) ≤ 16 * (a+b) :=
  (z.mul ..).trans (by gcongr)

theorem rect_cost {f : A.End} {N : ℕ} (rect : A.RectSum A f N) :
    m.shear _ f ≤ N * (16 * δ) := by
  obtain ⟨J,t,l,r,g,rfl⟩ := rect
  have nonneg := (z.nonneg _).trans (z.bit (fun _ => aid _))
  exact (z.sum_bound (fun i => z.knot_bound (l i) (r i))).trans <| by
    rw [Nat.card_eq_fintype_card]
    gcongr

end Play

end OAI.NumberTheory.Langlands.Recording.Console
