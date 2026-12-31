module

public import OAI.NumberTheory.Langlands.WireSys.Root
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.WireSys.CocycleProbe
import OAI.NumberTheory.Langlands.Meter.Stability

/-!
# Splitting is clopen

Given a continuous family of balanced cocycles *splitting in an attained
extension*, splitting in the base is both open and closed in the parameter.

Closedness is stability (compact fibers). Openness uses deck invariants:
a splitting in an extension sufficiently close on a small event to any base
cut must have a trivial deck orbit by NSS.
-/

public section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands

open scoped Ac
open Filter Topology

universe v

attribute [local instance 90] polishSpace_of_lc

variable {C : Ac.{v}} [Tensor C] {S T : WireSys C}
  [S.Independent] [S.Attained] [T.Independent] [T.Attained]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]
  {I : Type*} [TopologicalSpace I] {X : C}
  (eff : EffectiveTheorem.{v}) (f : S.Emb T)
  (p : I → S.Label (X ⊗ₒ X) G)
  (hb : ∀ i, S.Balanced X (p i))
  (hc : ∀ s, Continuous (fun i ↦ (p i).cell s))
  (hv : ∀ i, T.CanSplit X (f.label (p i)))

include eff hb hc hv

theorem eventually_canSplit_iff (j : I) :
    ∀ᶠ i in 𝓝 j, S.CanSplit X (p i) ↔ S.CanSplit X (p j) := by
  choose m hm using hv
  have pos := (hb j).pos
  have pos' := ((hb j).emb f).pos
  have hl (i) := ((hb i).emb f).law_splits (hm i)
  apply mem_iff_ultrafilter.mpr
  intro U hU
  have he (i) : f.label (p i) = (m i).edge := hm i
  obtain ⟨g,hg⟩ := Meter.tendsto_shift (U := U) m (m j) pos' (.of_forall hl)
    (fun s ↦ by
      simp only [← he]
      exact (f.isometry.continuous.tendsto _).comp (((hc s).tendsto j).mono_left hU))
  obtain ⟨W,hW⟩ := exists_probe G
  let R := T.mass X * (haarProb G).real W
  have hR : 0 < R := mul_pos pos' hW.pos
  have aux (i j) (u v : T.Label X G) (hu : T.Splits X (f.label (p i)) u)
      (hv : T.Splits X (f.label (p j)) v) (hd : dist (u.cell W) (v.cell W) < R)
      (hj : S.CanSplit X (p j)) : S.CanSplit X (p i) := by
    obtain ⟨x,hx⟩ := Emb.hasLabel_of_canSplit hj pos hv W
    have hr : rk (u.cell W) = R := by
      have h := u.measureReal_eq_mul_law W
      rw [((hb i).emb f).law_splits hu, u.measureReal_apply hW.meas, T.rk_bot, sub_zero,
        sub_zero] at h
      exact h
    have hk : Locked f u := hW.locked f u (z := x) (by rwa [hx, hr])
    obtain ⟨a,rfl⟩ := (f.hasLabel_range).mp (hk.descends eff (hb i) hu)
    exact ⟨a, f.label_splits.mp hu⟩
  change ∀ᶠ i in U, S.CanSplit X (p i) ↔ S.CanSplit X (p j)
  filter_upwards [Metric.tendsto_nhds.mp (hg W) R hR] with i hi
  exact ⟨aux j i _ _ ((hm j).shift g) (hm i) (by rwa [dist_comm]),
    aux i j _ _ (hm i) ((hm j).shift g) hi⟩

theorem connected_canSplit [PreconnectedSpace I] {i₀}
    (h : S.CanSplit X (p i₀)) (i : I) : S.CanSplit X (p i) := by
  have he := eventually_canSplit_iff eff f p hb hc hv
  have hc : IsClopen {j | S.CanSplit X (p j)} :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun j hj ↦
       (he j).mono fun _ e h ↦ hj (e.mp h)),
     isOpen_iff_mem_nhds.mpr fun j hj ↦ (he j).mono fun _ e ↦ e.mpr hj⟩
  change i ∈ {j | S.CanSplit X (p j)}
  rw [hc.eq_univ ⟨i₀,h⟩]
  trivial

end OAI.NumberTheory.Langlands.WireSys
