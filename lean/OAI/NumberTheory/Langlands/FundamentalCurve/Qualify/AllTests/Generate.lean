module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.AllTests.Tests
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Time
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Descend
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Detection

/-!
# Density of recovered displacements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac
open Jet

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable [MotionAPI] {M : PrimeMotion B.P G}

theorem AllTests.span (h : AllTests D M) (read : ReadsAll B) (hd : IsCover B D)
    (hv : M.Valid) (hm : M.retained ∈ cofinite)
    (H : Subgroup (TimeGroup G)) (hc : IsClosed (H : Set (TimeGroup G)))
    (ha : ∀ p ∈ M.retained, ∀ e, M.alpha p e ∈ H)
    (x : TimeGroup G) : x ∈ H := by
  let π (z : H) := TimeGroup.scalar (z : TimeGroup G)
  have onto := ontoTime read H hc M (mem_of_superset hm (fun p => ha p))
  have q : IsQuotientMap π := (closedScalar H hc).isQuotientMap
    (TimeGroup.scalar.continuous.comp continuous_subtype_val) onto
  let S : Subgroup G := H.comap (MonoidHom.inr ..)
  suffices ∀ g : G, g ∈ S by
    obtain ⟨y, hy⟩ := onto (TimeGroup.scalar x)
    have e : x = y.val * (1, y.val.2⁻¹ * x.2) :=
      Prod.ext ((congrArg Prod.fst hy).symm.trans (mul_one _).symm) (mul_inv_cancel_left ..).symm
    exact e.symm ▸ H.mul_mem y.2 (this _)
  apply detect hd S (hc.preimage (continuous_const.prodMk continuous_id))
  intro A Y hy fixed g
  have scalar : Member B.D A Y := by
    choose inv hinv using onto
    let F (z) := turn D A (inv z) Y

    have hlift : ∀ z ∈ H, F (TimeGroup.scalar z) = turn D A z Y := by
      intro z hz
      let y : TimeGroup G := inv (TimeGroup.scalar z)
      have e : y.1 = z.1 := congrArg (fun t : TimeGroup Unit => t.1) (hinv (TimeGroup.scalar z))
      let k := (y/z).2
      have eq : (1, k) = y/z := Prod.ext (div_eq_one.mpr e).symm rfl
      have fk := fixed k (show (1,k) ∈ H by rw [eq]; exact H.div_mem (inv _).property hz)
      rw [eq] at fk
      simpa using (turn_mul D A (y/z) z Y).trans (congrArg (turn D A z) fk)
    refine scalar_of_lift read hd H q.surjective M hv.places hv.sparse ha h A Y hy F ?_ hlift
    exact q.continuous_iff.mpr
      (((continuous_turn hd.continuous).comp continuous_subtype_val).congr
        fun z => (hlift z.val z.2).symm)
  change B.D.sub.mem (X := A) Y at scalar
  rw [← hd.fix, SubRightAct.mem_fix] at scalar
  exact scalar.2 g trivial

theorem AllTests.generate (h : AllTests D M) (read : ReadsAll B) (hd : IsCover B D)
    (hv : M.Valid) (hm : M.retained ∈ cofinite) :
    Dense (Subgroup.closure {z | ∃ p ∈ M.retained, ∃ e, z = M.alpha p e} :
      Set (TimeGroup G)) :=
  let H := Subgroup.closure {z | ∃ p ∈ M.retained, ∃ e, z = M.alpha p e}
  h.span read hd hv hm H.topologicalClosure H.isClosed_topologicalClosure
    fun p hp e => H.le_topologicalClosure (Subgroup.subset_closure ⟨p,hp,e,rfl⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
