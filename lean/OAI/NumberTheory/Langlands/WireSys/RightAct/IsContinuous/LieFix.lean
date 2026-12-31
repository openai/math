module

public import OAI.NumberTheory.Langlands.WireSys.ActAverage
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.QuotientSeparation

/-! Lie approximations within invariants. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G] [S.Complete] {a : S.RightAct G}

lemma IsContinuous.approx_lie_invariant (ha : a.IsContinuous)
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G))
    {x : S.pred X} (hx : (a.fix N).mem x) {r : ℝ} (hr : 0 < r) :
    ∃ q : LieQuotient G, N ≤ q.kernel ∧ ∃ y, (a.fix q.kernel).mem y ∧ dist x y < r := by
  let : IsClosed (N : Set G) := hN
  let π : G →ₜ* (G ⧸ N) := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  let U := {g | dist (a.act g x) x < r/2}
  have ho : IsOpen (π '' U) := QuotientGroup.isOpenMap_coe _
    (isOpen_lt ((ha x).dist continuous_const) continuous_const)
  obtain ⟨q,hq⟩ := LieQuotient.exists_kernel_subset (ho.mem_nhds
    (show 1 ∈ π '' U from ⟨1, by simpa [U], map_one π⟩))
  let q' := LieQuotient.ofHom (q.proj.comp π)
  have he : N = π.toMonoidHom.ker := (QuotientGroup.ker_mk' N).symm

  refine ⟨q', fun g hg => ?_, ?_⟩
  · change q.proj (π g) = 1
    have : π g = 1 := (le_of_eq he) hg
    rw [this, map_one]
  · have hd g (hg : g ∈ q'.kernel) : dist (a.act g x) x ≤ r/2 := by
      obtain ⟨h,hu,heq⟩ := hq ((q.proj_eq_one (π g)).mp hg)
      have e : g/h ∈ N := (ge_of_eq he) (show π (g/h) = 1 by rw [map_div, heq, div_self'])
      rw [← div_mul_cancel g h, RightAct.act_mul_app, hx _ e]
      exact le_of_lt hu
    obtain ⟨y,hy,hy'⟩ := ha.exists_fixed_subgroup _ q'.isClosed_kernel.isCompact hd
    exact ⟨_,hy,hy'.trans_lt (half_lt_self hr)⟩

end OAI.NumberTheory.Langlands.WireSys.RightAct

