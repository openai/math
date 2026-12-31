module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
import OAI.NumberTheory.Langlands.Meter.Cell

/-!
# Detection by the regular marker
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open _root_.MeasureTheory
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

theorem detect (hd : IsCover B D) (S : Subgroup G) (hc : IsClosed (S : Set G))
    (fix : ∀ (A : B.R.N) (Y : (B.R.ofN A).Cut), Member D A Y →
      (∀ k ∈ S, turn D A (1, k) Y = Y) → ∀ g, turn D A (1, g) Y = Y)
    (g : G) : g ∈ S := by
  by_contra hg
  obtain ⟨A, m, hm, hr⟩ := hd.regular
  have : (ae m.measure).NeBot := ae_neBot.mpr <| by
    intro he
    have h := m.measure_univ
    rw [B.R.wires.rk_top, hm, (show rk (⊥ : B.R.wires.pred A) = 0 from Sb.rk_bot _), he] at h
    simp at h
  let F := Ultrafilter.of (ae m.measure)
  have h : ((fun p : G × G => p.1⁻¹ * (p.2 * g)) ⁻¹' (S : Set G)ᶜ) ∈
      𝓝 (F.lim, F.lim) :=
    (hc.isOpen_compl.preimage (by fun_prop)).mem_nhds (by simpa)
  obtain ⟨V,hV,W,hW,h⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨U,sub,o,mem⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  let Z := U * (S : Set G)
  have mz : MeasurableSet Z := o.mul_right.measurableSet
  have rz {x k} (hx : x ∈ Z) (hk : k ∈ S) : x*k ∈ Z := by
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [mul_assoc]
    exact mul_mem_mul ha (S.mul_mem hb hk)

  have fixed (k) (hk : k ∈ S) :
      D.fiber.eval k (m.cell Z) = m.cell Z := by
    rw [hr.eval_cell]
    congr 1
    ext x
    exact ⟨fun hx => by simpa using rz (x := x * k⁻¹) hx hk, fun hx => rz hx (S.inv_mem hk)⟩
  have eq : D.fiber.eval g⁻¹ (m.cell Z) = m.cell Z :=
    fix A _ (hr.hasLabel Z) fixed _
  rw [hr.eval_cell, inv_inv,
    m.cell_eq_iff (mz.preimage (show Continuous (fun x => x * g) by fun_prop).measurable) mz] at eq
  obtain ⟨y, ey, uy⟩ := ((eq.filter_mono (Ultrafilter.of_le _)).and
      (show ∀ᶠ y in F.toFilter, y ∈ U from F.le_nhds_lim (o.mem_nhds mem))).exists
  have hy : y ∈ Z := ⟨y, uy, 1, S.one_mem, mul_one _⟩
  obtain ⟨a, ha, b, hb, hm⟩ := show y * g ∈ Z from ey.mpr hy
  have hn : a⁻¹ * (y * g) ∉ S := @h (a,y) ⟨(sub ha).1, (sub uy).2⟩
  exact hn (by rwa [← hm, inv_mul_cancel_left])

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
