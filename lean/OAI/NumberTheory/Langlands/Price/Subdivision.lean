module

public import OAI.NumberTheory.Langlands.MassBasic

/-!
# Mass as supremum over finite cut subdivisions
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology
open scoped Real

variable {C : TriCat.{0}} (P : Price C)

/-- Possible sums of absolute charges on pieces of a finite subdivision by cuts. -/
inductive CutSum : C → ℝ → Prop
| atom X : CutSum X ‖P.Z X‖
| split {p A X B a b} : P.IsCut p A X B → CutSum A a → CutSum B b → CutSum X (a + b)

theorem isLUB_mass (X : C) : IsLUB {r | P.CutSum X r} (P.mass X) := by
  constructor
  · intro r (h : P.CutSum X r)
    induction h with
    | atom X => exact P.norm_Z_le_mass X
    | split k _ _ a b => rw [P.mass_split k]; exact add_le_add a b
  · intro u hu
    have t : Tendsto (fun d => Real.cos (π * d) * P.mass X) (𝓝[>] 0) (𝓝 (P.mass X)) := by
      have h : Continuous (fun d => Real.cos (π * d) * P.mass X) := by fun_prop
      simpa using (h.continuousAt (x := 0)).mono_left nhdsWithin_le_nhds
    apply le_of_tendsto t
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with d hd
    suffices ∀ Y, ∃ r, P.CutSum Y r ∧ Real.cos (π * d) * P.mass Y ≤ r by
      obtain ⟨r, hr, le⟩ := this X
      exact le.trans (hu hr)
    refine P.induction_centered hd.1 ?_ ?_
    · intro p Y hy
      refine ⟨_, .atom Y, (P.cos_mul_mass_le_narrow hd.1 hd.2 hy).trans ?_⟩
      exact (le_abs_self _).trans (abs_turnRe_le ..)
    · rintro p A Y B k ⟨a, sa, la⟩ ⟨b, sb, lb⟩
      refine ⟨_, .split k sa sb, ?_⟩
      rw [P.mass_split k, mul_add]
      exact add_le_add la lb

end OAI.NumberTheory.Langlands.Price
