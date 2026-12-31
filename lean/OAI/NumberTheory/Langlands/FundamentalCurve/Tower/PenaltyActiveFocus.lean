module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Concentration in an active realization

The realization doesn't change the focusing filter of an atlas.
We use this to give observation certificates based on that filter.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac
open ArithmeticIntersections Arith Filter

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y : J}

namespace Realization

variable [AtlasMapAPI] (e : T.Realization J) [e.Valid]
    (A : T.Atlas) [A.Valid]

theorem d_atlas_kernel (w : ℝ) (p : Profile T.K) :
    ((e.atlas A).tape.T w).d ((e.atlas A).label.kernel w p) =
      (A.tape.T w).d (A.label.kernel w p) := by
  rw [AtlasMapAPI.atlas_kernel A e.strong e.preserves]
  exact e.strong.d (A.tape.T w) _

theorem height_atlas (w : ℝ) (p : Profile T.K) :
    (e.atlas A).label.source.height w p = A.label.source.height w p := by
  rw [KernelSource.height, KernelSource.height, e.d_atlas_kernel]
  rfl

theorem focus_atlas (w : ℝ) (U : Set T.Z) (c : ℝ) (p : Profile T.K) :
    (e.atlas A).label.source.Focus w U c p ↔ A.label.source.Focus w U c p := by
  constructor
  · rintro ⟨a,b,d,h,t⟩
    rw [e.height_atlas] at t
    exact ⟨a,b,d,h,t⟩
  · rintro ⟨a,b,d,h,t⟩
    refine ⟨a,b,d,h,?_⟩
    rw [e.height_atlas]
    exact t

theorem focusing_atlas (w : ℝ) (z : T.Z) :
    (e.atlas A).label.source.focusing w z = A.label.source.focusing w z := by
  ext s
  simp only [← eventually_mem_set, KernelSource.eventually_focusing, e.focus_atlas]
  rfl

end Realization

namespace Active

variable [ActiveTapeAPI] [T.Valid]
    (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

theorem source_good : (e.atlas A).label.source.Good e.tower.sample 1 :=
  letI := e.atlas_valid A
  letI := e.tower_valid
  (e.atlas A).isTape.source_good

theorem rational_kernel {w : ℝ} (hw : 0 ≤ w) (p : Profile T.K) :
    (e.F.bundle (A.wire hw)).Rational (e.cut (A.kernel y hw p)) ↔
      A.label.source.height w p ≠ ⊤ := by
  rw [e.cut_kernel, ← e.height_atlas, (e.source_good A).height_ne_top hw]
  exact Bundle.d_ne_bot.symm

theorem eventually_rational_kernel {w : ℝ} (hw : 0 ≤ w) (z : T.Z) :
    ∀ᶠ f in A.label.source.focusing w z,
      (e.F.bundle (A.wire hw)).Rational (e.cut (A.kernel y hw f)) :=
  (A.label.source.eventually_focus w Filter.univ_mem zero_lt_one).mono
    fun _ h => (e.rational_kernel A hw _).mpr (h.cheap.trans_lt ENNReal.ofReal_lt_top).ne

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
