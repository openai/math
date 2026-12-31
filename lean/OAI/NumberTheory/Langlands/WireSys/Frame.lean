module

public import OAI.NumberTheory.Langlands.WireSys.OrbitTag
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel.RegularLaw
import OAI.NumberTheory.Langlands.Meter.TagOps

/-!
# A probe framing a regular label

The orbit tags comparing two copies of the label give disjoint invariant cuts containing
the small diagonal rectangle and its off-diagonal translates, respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac
open Filter _root_.Topology _root_.MeasureTheory

variable {C : Ac} [Tensor C] {S : WireSys C} {X : C}
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace RightAct

variable [S.Independent] [S.Complete] {a : S.RightAct G} {m : S.Label X G}
variable (hm : a.Covariant m) (ha : a.IsContinuous)
include hm ha

theorem diagonal {V W T : Set G} (hv : MeasurableSet V) (hw : MeasurableSet W)
    (ht : MeasurableSet T) (sub : ∀ x ∈ V, ∀ y ∈ W, y * x⁻¹ ∈ T) :
    S.ten.rect (m.cell V) (m.cell W) ≤ a.orbitTag m (m.cell T) := by
  classical
  unfold TensorPP.rect
  rw [inf_comm]
  refine (((m.isTag_const (S.pair X X) (m.cell W)).inf_cell hv).le_iff
    (ha.isTag ..)).mpr (.of_forall fun x => ?_)
  beta_reduce
  rw [hm.cell]
  by_cases h : x ∈ V
  · rw [Set.piecewise_eq_of_mem _ _ _ h]
    exact m.cell_mono hw (measurable_mul_const _ ht) (fun _ hy => sub x h _ hy)
  · simp [h]

theorem pair {U V T : Set G} (hv : MeasurableSet V) (ht : MeasurableSet T)
    (small : ∀ x ∈ V, ∀ y ∈ V, y*x⁻¹ ∈ T)
    (out : ∀ x ∈ V, ∀ t ∈ T, ∀ y ∈ V, x⁻¹*t⁻¹*y ∈ U) :
    ∃ Y Z, (a.fix Set.univ).mem Y ∧ (a.fix Set.univ).mem Z ∧ Y ⊓ Z = ⊥ ∧
      S.ten.rect (m.cell V) (m.cell V) ≤ Y ∧
      ∀ g ∉ U, S.ten.rect (a.act g (m.cell V)) (m.cell V) ≤ Z := by
  refine ⟨_,_,ha.fixed hm (m.cell T),ha.fixed hm (m.cell Tᶜ), ?_,
    diagonal hm ha hv hv ht small,fun g hg => ?_⟩
  · rw [← ha.orbitTag_inf, ← m.cell_inter ht ht.compl, Set.inter_compl_self,m.cell_empty,
      a.orbitTag_of_fix m (a.fix Set.univ).bot]
    simp
  · rw [hm.cell]
    refine diagonal hm ha (measurable_mul_const _ hv) hv ht.compl
      (fun x hx y hy hit => hg ?_)
    simpa [mul_assoc] using out (x*g⁻¹) hx (y*x⁻¹) hit y hy

end RightAct

namespace SubRightAct

variable [S.Independent] {a : S.SubRightAct G} [a.sub.sys.Complete] {m : S.Label X G}

theorem frame (hm : a.RegularLabel m) (ha : a.IsContinuous)
    {U} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ u : S.pred X, a.sub.mem u ∧ 0 < rk u ∧
      ∃ Y Z, (a.fix Set.univ).mem Y ∧ (a.fix Set.univ).mem Z ∧ Y ⊓ Z = ⊥ ∧
        S.ten.rect u u ≤ Y ∧ ∀ g ∉ U, S.ten.rect (a.eval g u) u ≤ Z := by
  obtain ⟨A,hA,R,hR,h⟩ := mem_nhds_prod_iff.mp
    (((continuous_fst.inv.mul continuous_snd.fst.inv).mul continuous_snd.snd).continuousAt
      (x := ((1:G),(1:G),(1:G))) (by simpa using hU))
  obtain ⟨T₀,hT₀,B,hB,q⟩ := mem_nhds_prod_iff.mp hR
  obtain ⟨T,sub,openT,oneT⟩ := mem_nhds_iff.mp hT₀
  obtain ⟨D,hD,E,hE,r⟩ := mem_nhds_prod_iff.mp
    ((continuous_snd.mul continuous_fst.inv).continuousAt
      (x := ((1:G),(1:G))) (by simpa using openT.mem_nhds oneT))
  obtain ⟨V,i,o,n⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hA hB) (inter_mem hD hE))
  refine ⟨m.cell V,hm.hasLabel V,?_,?_⟩
  · have pos : 0 < m.law V := by
      rw [hm.haar_law]
      exact o.measure_pos _ ⟨_,n⟩
    by_contra! le
    rw [Meter.law,Measure.smul_apply,m.measure_apply o.measurableSet,S.rk_bot,sub_zero,
      ENNReal.ofReal_of_nonpos le,smul_zero] at pos
    exact lt_irrefl _ pos
  · obtain ⟨m,rfl⟩ := hm.hasLabel.exists_lift
    obtain ⟨Y,Z,y,z,d,lo,out⟩ := RightAct.pair ((regularLabel_iff m).mp hm) ha
      o.measurableSet openT.measurableSet
      (fun x hx y hy => @r (x,y) ⟨(i hx).2.1,(i hy).2.2⟩)
      (U := U) (fun x hx t ht y hy =>
        @h (x,t,y) ⟨(i hx).1.1,@q (t,y) ⟨sub ht,(i hy).1.2⟩⟩)
    refine ⟨_,_,⟨Y,y,rfl⟩,⟨Z,z,rfl⟩,congrArg a.sub.incl.app d,lo,fun g hg => ?_⟩
    change S.ten.rect (a.eval g (a.sub.incl (m.cell V))) _ ≤ _
    rw [a.eval_incl]
    exact out g hg

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
