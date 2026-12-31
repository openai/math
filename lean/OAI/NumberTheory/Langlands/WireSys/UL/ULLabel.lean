module

public import OAI.NumberTheory.Langlands.WireLabel
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
import OAI.NumberTheory.Langlands.LabelTensor

/-!
# Labels represented cellwise in a wire ultraproduct

An exact representative (`RepLabel`) is one that works for every fixed event.
Such representatives exist if and only if the measures have a setwise limit
(along the ultrafilter). This is particularly suitable for fixed laws.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WireSys.UL

open Filter Topology MeasureTheory
open scoped Ac

variable {C : Ac} [Tensor C] {I : Type*} {U : UFrame I} {S : I → WireSys C} {T : WireSys C}
  {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
  (Q : UL U S T) {X Y : C}

/-- Exact eventwise representative. -/
def RepLabel (m : ∀ i, (S i).Label X G) (n : T.Label X G) : Prop :=
  ∀ s, Q.cls (fun i ↦ (m i).cell s) = n.cell s

theorem exists_repLabel (m : ∀ i, (S i).Label X G) {μ : Measure G}
    (h : ∀ s, MeasurableSet s → Tendsto (fun i ↦ (m i).measure s) U.f (𝓝 (μ s))) :
    ∃ n, Q.RepLabel m n ∧ n.measure = μ := by
  refine ⟨⟨fun s ↦ Q.cls (fun i ↦ (m i).cell s), μ,
    by simp, by simp, fun hs ht ↦ by simp [Meter.cell_inter _ hs ht],
    fun hs ht ↦ by simp [Meter.cell_union _ hs ht],
    fun hs ↦ by simp [Meter.cell_not_meas _ hs], ?_⟩, fun _ ↦ rfl, rfl⟩
  intro s hs
  refine tendsto_nhds_unique (h s hs) ?_
  simp only [Meter.measure_apply _ hs, RankPP.rk_bot, sub_zero]
  exact ENNReal.tendsto_ofReal (Q.tendsto_rk _)

theorem exists_repLabel_of_law (m : ∀ i, (S i).Label X G)
    {μ : Measure G} [IsFiniteMeasure μ] (hm : ∀ᶠ i in U.f, (m i).law = μ) :
    ∃ n, Q.RepLabel m n ∧ (0 < T.mass X → n.law = μ) := by
  obtain ⟨n, hn, h⟩ := Q.exists_repLabel m (μ := ENNReal.ofReal (T.mass X) • μ)
    (fun s _ ↦ by
      rw [Measure.smul_apply, smul_eq_mul]
      apply (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Q.tendsto_mass X))
        (.inr (measure_ne_top μ s))).congr'
      filter_upwards [hm] with i hi
      conv_rhs => rw [← Meter.smul_law (m i)]
      rw [hi, Meter.measure_univ_label]
      rfl)
  refine ⟨n, hn, fun hX ↦ ?_⟩
  rw [Meter.law, Meter.measure_univ_label, h, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hX).ne' ENNReal.ofReal_ne_top, one_smul]

variable {Q} {m : ∀ i, (S i).Label X G} {n : T.Label X G}
namespace RepLabel

theorem mk (h : ∀ s, MeasurableSet s → Q.cls (fun i ↦ (m i).cell s) = n.cell s) :
    Q.RepLabel m n := by
  intro s
  by_cases hs : MeasurableSet s
  · exact h s hs
  · simp [Meter.cell_not_meas _ hs]

theorem unique (h : Q.RepLabel m n) {p} (hp : Q.RepLabel m p) : n = p :=
  Meter.ext fun s _ ↦ (h s).symm.trans (hp s)

theorem congr (h : Q.RepLabel m n) {m' : ∀ i, (S i).Label X G}
    (e : ∀ᶠ i in U.f, m i = m' i) : Q.RepLabel m' n :=
  fun s ↦ (Q.cls_congr (by filter_upwards [e] with i hi; rw [hi])).trans (h s)

theorem tendsto (h : Q.RepLabel m n) {s} (hs : MeasurableSet s) :
    Tendsto (fun i ↦ (m i).measure s) U.f (𝓝 (n.measure s)) := by
  simp only [Meter.measure_apply _ hs, RankPP.rk_bot, sub_zero, ← h s]
  exact ENNReal.tendsto_ofReal (Q.tendsto_rk _)

theorem map (h : Q.RepLabel m n) (f : G → H) (hf : Measurable f) :
    Q.RepLabel (fun i ↦ (m i).map f hf) (n.map f hf) :=
  mk fun _ hs ↦ by simp only [Meter.cell_map _ hs]; exact h _

theorem cyl (h : Q.RepLabel m n) (Y : C) :
    Q.RepLabel (fun i ↦ (m i).cyl Y) (n.cyl Y) :=
  fun s ↦ by simp only [Meter.cell_push, rankCyl_apply, Q.cls_cyl, h s]

theorem lcyl (h : Q.RepLabel m n) (Y : C) :
    Q.RepLabel (fun i ↦ (m i).lcyl Y) (n.lcyl Y) :=
  fun s ↦ by simp only [Meter.cell_push, rankLCyl_apply, Q.cls_lcyl, h s]

theorem iso (h : Q.RepLabel m n) (e : IsoA X Y) :
    Q.RepLabel (fun i ↦ (m i).iso e) (n.iso e) :=
  fun s ↦ by simp only [Meter.cell_push, RankPP.rankIso_apply, Q.cls_map, h s]

variable {m : ∀ i, (S i).Label (X ⊗ₒ Y) G} {n : T.Label (X ⊗ₒ Y) G}

theorem cyl12 (h : Q.RepLabel m n) (Z : C) :
    Q.RepLabel (fun i ↦ (m i).cyl12 Z) (n.cyl12 Z) :=
  fun s ↦ by simp only [Meter.cell_push, rankCyl12_apply, TensorPP.cyl12,
    Q.cls_map, Q.cls_cyl, h s]

theorem cyl13 (h : Q.RepLabel m n) (Z : C) :
    Q.RepLabel (fun i ↦ (m i).cyl13 Z) (n.cyl13 Z) :=
  fun s ↦ by simp only [Meter.cell_push, rankCyl13_apply, TensorPP.cyl13,
    TensorPP.cyl12, Q.cls_map, Q.cls_cyl, h s]

end RepLabel

variable {R : WireSys C} (Q)

theorem repLabel_lift (f : ∀ i, R.Emb (S i)) (m : R.Label X G) :
    Q.RepLabel (fun i ↦ (f i).label m) ((Q.lift f).label m) :=
  fun _ ↦ by simp only [Meter.cell_push, Emb.rankHom_apply, lift_app]

theorem repLabel_diag_iff (Q : UL U (fun _ ↦ R) T)
    {m : I → R.Label X G} {n : R.Label X G} :
    Q.RepLabel m (Q.diag.label n) ↔
      ∀ s, Tendsto (fun i ↦ (m i).cell s) U.f (𝓝 (n.cell s)) := by
  simp only [RepLabel, Meter.cell_push, Emb.rankHom_apply, diag_app,
    Q.eq_iff, ← tendsto_iff_dist_tendsto_zero]

variable {Q}

theorem RepLabel.mapEmb {I : Type} {U : UFrame I} {S S' : I → WireSys C}
    {Q : UL U S T} {m : ∀ i, (S i).Label X G}
    (h : Q.RepLabel m n) (Q' : UL U S' R) (f : ∀ i, (S i).Emb (S' i)) :
    Q'.RepLabel (fun i ↦ (f i).label (m i)) ((Q.mapEmb Q' f).label n) :=
  fun s ↦ by simp only [Meter.cell_push, Emb.rankHom_apply, ← h s, mapEmb_cls]

end OAI.NumberTheory.Langlands.WireSys.UL
