module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
Openness in the queried cut, after wasting budget.
Apply at a specialization junction through branch fibres.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter _root_.Topology

namespace LatticeModifications

open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

open Query in
lemma Terrain.tender_nhds {t : Terrain l y} {w n} {x}
    (h : t.tender o w (n+1) x) : ∀ᶠ z in 𝓝 x, t.tender o w n z := by
  have lt : toll (n+1) < toll n := by
    apply one_div_lt_one_div_of_lt (by positivity)
    gcongr; exact n.lt_succ_self
  have hr : rk x < (t.sched.harvest w.forget + toll n) * t.unit B.gears w :=
    h.1.trans_lt (mul_lt_mul_of_pos_right (by gcongr) (unit_pos ..))
  have hg : gap x x < toll n * w.mass - toll (n+1) * w.mass := by
    rw [gap_self, sub_pos]
    exact mul_lt_mul_of_pos_right lt w.mass_pos
  have cg : Continuous (gap x) := continuous_gap.comp (continuous_const.prodMk continuous_id)
  filter_upwards [continuous_rk.continuousAt.eventually (gt_mem_nhds hr),
    cg.continuousAt.eventually (gt_mem_nhds hg)] with z hz gz
  refine ⟨hz.le, fun r hr => (gap_triangle _ x _).trans ?_⟩
  exact (add_le_add (h.2 _ (rects_mono _ _ _ n.le_succ hr)) le_rfl).trans
    (le_sub_iff_add_le'.mp gz.le)

namespace Tender

variable {X : I → WireSys B.N}

lemma Pays.actual_along {b : U.Branch V} (e : ∀ i, (X i).Emb o.sys)
    {T : I → Terrain l y} {A z}
    {x : Bid S X (lot A z)} {u}
    (h : Pays (fun i => WireSys.Junction.along (b.over i) (fun _ => e i)) b x u)
    (p : Pass (actual o T) U A z (fun i => e i (x i))) :
    Pass (actual o (T ∘ b.base)) V A (z ∘ b.base) u := by
  obtain ⟨c,hc,hu⟩ := h
  intro n
  have h₁ : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, actual o T i (lot A z i) n (c i j) := by
    filter_upwards [hc, p (n+1)] with i hi hpi
    have ht : Tendsto (c i) (b.over i).f (𝓝 (e i (x i))) :=
      tendsto_iff_dist_tendsto_zero.mpr ((WireSys.Junction.valid_along
        _ (fun _ => e i)).same hi (WireSys.Junction.along_rel ..))
    exact ht.eventually (Terrain.tender_nhds hpi)
  filter_upwards [hu, b.assemble.mpr h₁] with j hj hj'
  rw [← hj]
  exact hj'

end Tender
end LatticeModifications
end OAI.NumberTheory.Langlands
