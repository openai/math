module

public import OAI.NumberTheory.Langlands.Meter.TagBasic

/-!
# Lattice operations on tags; localization and distance formulas
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

open Langlands

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {S : Type*} [MeasurableSpace S]

open Topology Filter
open scoped Langlands.RankMetric

variable (m : Meter α S) (P : IndepPair α β γ)
  {x y : S → β} {a b : γ}

section
variable (f g : SimpleFunc S β)

theorem simpleTag_sup :
    m.simpleTag P (f ⊔ g) = m.simpleTag P f ⊔ m.simpleTag P g := by
  let z := f.pair g
  rw [simpleTag_fiber _ _ _ z (fun p ↦ p.1 ⊔ p.2) (fun _ ↦ rfl),
    simpleTag_fiber _ _ f z Prod.fst (fun _ ↦ rfl), simpleTag_fiber _ _ g z Prod.snd
      (fun _ ↦ rfl)]
  simp only [P.rect_sup]
  rw [← Finset.sup_sup]
  rfl

theorem simpleTag_inf :
    m.simpleTag P (f ⊓ g) = m.simpleTag P f ⊓ m.simpleTag P g := by
  let z := f.pair g
  rw [simpleTag_fiber _ _ _ z (fun p ↦ p.1 ⊓ p.2) (fun _ ↦ rfl),
    simpleTag_fiber _ _ f z Prod.fst (fun _ ↦ rfl), simpleTag_fiber _ _ g z Prod.snd
      (fun _ ↦ rfl)]
  rw [((m.onLeft P).cell_supIndep (fun _ _ ↦ z.measurableSet_fiber _) (fiber_disjoint z)).inf_sup_sup]
  · simp only [P.rect_inf_rect,inf_idem]
  · exact fun _ _ ↦ inf_le_left
  · exact fun _ _ ↦ inf_le_left

end

namespace IsTag
variable {m P}

theorem sup (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    m.IsTag P (fun s ↦ x s ⊔ y s) (a ⊔ b) := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  obtain ⟨f,hf,ha⟩ := isTag_iff.mp hx
  obtain ⟨g,hg,hb⟩ := isTag_iff.mp hy
  exact isTag_iff.mpr ⟨fun i ↦ f i ⊔ g i,
    (hf.and hg).mono fun _ h ↦ h.1.sup_nhds h.2,
    by simp only [simpleTag_sup]; exact ha.sup_nhds hb⟩

theorem inf (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    m.IsTag P (fun s ↦ x s ⊓ y s) (a ⊓ b) := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  obtain ⟨f,hf,ha⟩ := isTag_iff.mp hx
  obtain ⟨g,hg,hb⟩ := isTag_iff.mp hy
  exact isTag_iff.mpr ⟨fun i ↦ f i ⊓ g i,
    (hf.and hg).mono fun _ h ↦ h.1.inf_nhds h.2,
    by simp only [simpleTag_inf]; exact ha.inf_nhds hb⟩

theorem integrable_rdist (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    Integrable (fun s ↦ rdist (x s) (y s)) m.measure := by
  let := Ranked.metricSpace β
  exact Integrable.of_bound (hx.measurable.dist hy.measurable) _
    (.of_forall fun _ ↦ norm_rdist_le ..)

theorem gap_eq (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    gap a b = ∫ s, gap (x s) (y s) ∂m.measure := by
  simpa only [gap,rdist_of_le inf_le_left] using (hx.inf hy).rdist_eq hx

theorem eq_iff (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    a = b ↔ x =ᵐ[m.measure] y := by
  rw [← rdist_eq_zero,hx.rdist_eq hy,
    integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ rdist_nonneg ..)
      (hx.integrable_rdist hy)]
  exact ⟨fun h ↦ h.mono fun _ ↦ rdist_eq_zero.mp, fun h ↦ h.mono fun _ ↦ rdist_eq_zero.mpr⟩

theorem le_iff (hx : m.IsTag P x a) (hy : m.IsTag P y b) :
    a ≤ b ↔ x ≤ᵐ[m.measure] y := by
  rw [← inf_eq_left,(hx.inf hy).eq_iff hx]
  exact ⟨fun h ↦ h.mono fun _ ↦ inf_eq_left.mp, fun h ↦ h.mono fun _ ↦ inf_eq_left.mpr⟩

end IsTag

section Local
variable {s : Set S} [DecidablePred (· ∈ s)]

theorem isTag_plate (hs : MeasurableSet s) :
    m.IsTag P (s.piecewise (fun _ ↦ ⊤) (fun _ ↦ ⊥)) ((m.onLeft P).cell s) := by
  let f := SimpleFunc.piecewise s hs (SimpleFunc.const _ (⊤ : β)) (SimpleFunc.const _ ⊥)
  have he (t) : f t = if t ∈ s then ⊤ else ⊥ := by
    by_cases t ∈ s <;> simp [f, *]
  have h := (m.splits_simpleTag P f s hs).symm
  rw [simpleTag_inf_cell _ _ _ hs (fun t ht ↦ (he t).trans (ite_eq_left ht)),
    simpleTag_inf_cell _ _ _ hs.compl (fun t ht ↦ (he t).trans (ite_eq_right ht)),
    P.rect_top,P.rect_bot,sup_bot_eq,← cell_onLeft] at h
  rw [← h]
  exact (m.isTag_simpleTag P f).congr (.of_forall fun _ ↦ he _)

variable {m P}

theorem IsTag.inf_cell (hx : m.IsTag P x a) (hs : MeasurableSet s) :
    m.IsTag P (s.piecewise x (fun _ ↦ ⊥)) (a ⊓ (m.onLeft P).cell s) :=
  (hx.inf (m.isTag_plate P hs)).congr (.of_forall fun t ↦ by by_cases t ∈ s <;> simp [*])

theorem IsTag.piecewise (hx : m.IsTag P x a) (hy : m.IsTag P y b) (hs : MeasurableSet s) :
    m.IsTag P (s.piecewise x y) ((a ⊓ (m.onLeft P).cell s) ⊔ (b ⊓ (m.onLeft P).cell sᶜ)) := by
  classical
  exact ((hx.inf_cell hs).sup (hy.inf_cell hs.compl)).congr
    (.of_forall fun t ↦ by by_cases t ∈ s <;> simp [*])

end Local

namespace IsTag

variable {m P} (hx : m.IsTag P x a) (hy : m.IsTag P y b) {s : Set S}
include hx hy

theorem rdist_inf_cell (hs : MeasurableSet s) :
    rdist (a ⊓ (m.onLeft P).cell s) (b ⊓ (m.onLeft P).cell s) =
      ∫ t in s, rdist (x t) (y t) ∂m.measure := by
  classical
  rw [(hx.inf_cell hs).rdist_eq (hy.inf_cell hs),← integral_indicator hs]
  exact integral_congr_ae (.of_forall fun t ↦ by by_cases t ∈ s <;> simp [*])

theorem rdist_inf_cell_le (hs : MeasurableSet s) {r : ℝ}
    (h : ∀ᵐ t ∂m.measure, t ∈ s → rdist (x t) (y t) ≤ r) :
    rdist (a ⊓ (m.onLeft P).cell s) (b ⊓ (m.onLeft P).cell s) ≤ m.measure.real s * r := by
  rw [hx.rdist_inf_cell hy hs, ← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_ae ((hx.integrable_rdist hy).integrableOn) (integrable_const _)
    ((ae_restrict_iff' hs).mpr h)

omit hy

theorem rdist_rect_le (hs : MeasurableSet s) {c : β} {r : ℝ}
    (h : ∀ᵐ t ∂m.measure, t ∈ s → rdist (x t) c ≤ r) :
    rdist (a ⊓ (m.onLeft P).cell s) (P.rect (m.cell s) c) ≤ m.measure.real s * r := by
  rw [IndepPair.rect, inf_comm (P.left _)]
  exact hx.rdist_inf_cell_le (m.isTag_const P c) hs h

theorem rk_inf_cell (hs : MeasurableSet s) (h : rk (⊥ : β) = 0) :
    rk (a ⊓ (m.onLeft P).cell s) = ∫ t in s, rk (x t) ∂m.measure := by
  classical
  rw [(hx.inf_cell hs).rk_eq h, ← integral_indicator hs]
  exact integral_congr_ae (.of_forall fun t ↦ by by_cases t ∈ s <;> simp [*])

end IsTag

variable [MetricSpace β] [RankMetric β] [RankCC γ]
  (hx : AEStronglyMeasurable x m.measure) (hy : AEStronglyMeasurable y m.measure)
include hx hy

theorem tag_le_iff : m.tag P x ≤ m.tag P y ↔ x ≤ᵐ[m.measure] y :=
  (m.isTag_tag P hx).le_iff (m.isTag_tag P hy)

theorem tag_eq_iff : m.tag P x = m.tag P y ↔ x =ᵐ[m.measure] y :=
  (m.isTag_tag P hx).eq_iff (m.isTag_tag P hy)

theorem tag_sup : m.tag P (fun t ↦ x t ⊔ y t) = m.tag P x ⊔ m.tag P y :=
  ((m.isTag_tag P hx).sup (m.isTag_tag P hy)).tag_eq

theorem tag_inf : m.tag P (fun t ↦ x t ⊓ y t) = m.tag P x ⊓ m.tag P y :=
  ((m.isTag_tag P hx).inf (m.isTag_tag P hy)).tag_eq

variable {s : Set S} [DecidablePred (· ∈ s)]

theorem tag_piecewise (hs : MeasurableSet s) : m.tag P (s.piecewise x y) =
    (m.tag P x ⊓ (m.onLeft P).cell s) ⊔ (m.tag P y ⊓ (m.onLeft P).cell sᶜ) :=
  ((m.isTag_tag P hx).piecewise (m.isTag_tag P hy) hs).tag_eq

omit hy

theorem tag_inf_cell (hs : MeasurableSet s) :
    m.tag P x ⊓ (m.onLeft P).cell s = m.tag P (s.piecewise x (fun _ ↦ ⊥)) :=
  ((m.isTag_tag P hx).inf_cell hs).tag_eq.symm

end OAI.NumberTheory.Langlands.Meter
