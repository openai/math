module

public import OAI.NumberTheory.Langlands.WireSys.OrbitTag
import OAI.NumberTheory.Langlands.Meter.TagOps
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Correlation witnesses in wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Make

open WireSys Set Filter MeasureTheory
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} [S.Independent] {X Y : C}
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

def TagSpec (m : S.Label X G)
    (k : G → S.pred Y) (y : S.pred Y) (t : S.pred (Y ⊗ₒ X)) : Prop :=
  ∀ (E : Set G), MeasurableSet E →
    rk (t ⊓ S.ten.lcyl Y (m.cell E)) = m.measure.real E * rk y ∧
    ∀ (g : G) (ε), (∀ u ∈ E, dist (k u) (k g) ≤ ε) →
      dist (t ⊓ S.ten.lcyl Y (m.cell E)) (S.ten.rect (k g) (m.cell E))
        ≤ m.measure.real E * ε

theorem exists_tag [S.Complete] {a : S.RightAct G}
    (h : a.IsContinuous) {m : S.Label X G}
    (hm : a.Covariant m) (y : S.pred Y) :
    ∃ t, (a.fix univ).mem t ∧ TagSpec m (fun g => a.act g y) y t := by
  have ht := h.isTag m y
  refine ⟨S.map (tBraid _ _).hom (a.orbitTag m y), (a.fix univ).map _ (h.fixed hm y),
    fun E he => ?_⟩
  unfold TensorPP.lcyl
  rw [← S.map_hom_inf, S.rk_map_hom]
  constructor
  · refine (ht.rk_inf_cell he (by simp)).trans ?_
    simp only [Emb.rk_app, setIntegral_const, smul_eq_mul]
  · intro g ε h
    rw [← S.ten.braid_rect, S.dist_map_hom]
    exact ht.rdist_rect_le he (c := a.act g y) (Eventually.of_forall h)

theorem sub_tag (a : S.SubRightAct G) [a.sub.sys.Complete]
    (h : a.IsContinuous) {m : S.Label X G}
    (hm : a.RegularLabel m) (y : S.pred Y) (hy : a.sub.mem y) :
    ∃ t, (a.fix univ).mem t ∧ TagSpec m (fun g => a.eval g y) y t := by
  obtain ⟨n,rfl⟩ := hm.hasLabel.exists_lift
  let y' : a.sub.sys.pred Y := ⟨_,hy⟩
  obtain ⟨t,ht,sp⟩ := exists_tag h ((a.regularLabel_iff _).mp hm) y'
  refine ⟨a.sub.incl t, a.mem_fix.mpr ⟨t.2, ?_⟩, ?_⟩
  · intro g hg
    rw [a.eval_incl, a.action.mem_fix.mp ht g hg]
  · change TagSpec _ (fun g => a.eval g (a.sub.incl y')) (a.sub.incl y') _
    intro E he
    simp only [a.eval_incl, Emb.cell_label, Emb.measure_label, ← Emb.app_rect,
      ← Emb.app_lcyl, ← RawPP.Hom.app_inf, Emb.rk_app, Emb.dist_app]
    exact sp E he

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Make
