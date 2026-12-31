module
public import OAI.NumberTheory.Langlands.Profile.StrictCover
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Tightening
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Approximating arbitrary profiles below a lower semicontinuous bound. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open Profile Filter Topology TimeGroup _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G]

open scoped NNReal in
theorem paint {P : Profile G → Prop} (fill : FillsRoofs P)
    {f F : Profile G} (le : f ≤ F) (low : LowerSemicontinuous F) :
    ∃ g : ℕ → Profile G, (∀ n, P (g n)) ∧ (∀ n, g n ≤ F) ∧ Tendsto g atTop (𝓝 f) ∧
      ∀ᵐ x ∂kappa G, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  obtain ⟨u,inc,bd,tend⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ≥0) < 1 by simp)
  obtain ⟨k,t⟩ := f.exists_tightening' (kappa G) inc.monotone bd tend
  let s := {g | P g ∧ g ≤ F}
  have cl (n) : k n ∈ closure s := by
    obtain ⟨a,c⟩ := fill (k n).isRoof_shadow
    have cover : F.Covers (k n).shadow := by
      rintro ⟨x,y⟩ h
      rw [(t.tight n).shadow_eq] at h
      have p : 0 < f x := h.1.trans_le (t.le n x)
      exact h.2.2.trans_lt ((t.bound n x).trans_lt ((mul_lt_of_lt_one_left p
        (by exact_mod_cast t.strict n)).trans_le (le x)))
    have lim : Tendsto a atTop (𝓝 (k n)) := by
      simpa [(t.tight n).profile] using c.tendsto
    apply mem_closure_of_tendsto lim
    filter_upwards [c.eventually_covers low cover] with m hm
    refine ⟨c.good m, fun x => ?_⟩
    rcases lt_or_ge 0 (a m x) with h|h
    · exact (hm (x, a m x) (subset_closure (s := (a m).subgraph) ⟨h,h.le,le_rfl⟩)).le
    · exact h.trans (F.nonneg x)
  obtain ⟨g,gs,gt⟩ := mem_closure_iff_seq_limit.mp
    (isClosed_closure.mem_of_tendsto t.tendsto (Eventually.of_forall cl))
  have h : TendstoInMeasure (kappa G) (fun n => (g n).toFun) atTop f := by
    refine TendstoInMeasure.congr (fun n => (g n).coeFn_toL1) f.coeFn_toL1 ?_
    exact tendstoInMeasure_of_tendsto_Lp ((continuous_toL1.tendsto f).comp gt)
  obtain ⟨i,hi,ae⟩ := h.exists_seq_tendsto_ae
  exact ⟨g ∘ i, fun n => (gs _).1, fun n => (gs _).2, gt.comp hi.tendsto_atTop, ae⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
