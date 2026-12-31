module

public import OAI.NumberTheory.Langlands.Meter.TagOps
public import OAI.NumberTheory.Langlands.MeterTensor

/-!
# Section labels as tags

A tensor label's cell is the tag by the first label of the family of sections
in the second label.
-/

public section

namespace OAI.NumberTheory.Langlands.Meter
open Filter Topology MeasureTheory Set

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ] [RankCC γ]
  {S : Type*} [MeasurableSpace S] {T : Type*} [MeasurableSpace T]
  (m : Meter α S) (P : IndepPair α β γ)


theorem isTag_limit [MetricSpace β] [RankMetric β] [MetricSpace γ] [RankMetric γ]
    {f : ℕ → S → β} {w : ℕ → γ} {x : S → β} {a : γ}
    (h : ∀ i, m.IsTag P (f i) (w i))
    (hx : ∀ᵐ s ∂m.measure, Tendsto (fun i ↦ f i s) atTop (𝓝 (x s)))
    (ha : Tendsto w atTop (𝓝 a)) : m.IsTag P x a := by
  have ht := m.isTag_tag P (aestronglyMeasurable_of_tendsto_ae _ (fun i ↦ (h i).measurable) hx)
  rwa [← tendsto_nhds_unique (ht.tendsto h hx) ha]

/-- If a label is given by tagging a family of labels, to verify this it suffices
to check a generator and complements. -/
theorem isTag_kernel_of_generateFrom (p : Meter γ T) (q : S → Meter β T)
    {D : Set (Set T)} (hD : MeasurableSpace.generateFrom D = ‹MeasurableSpace T›)
    (h : ∀ A ∈ D, m.IsTag P (fun s ↦ (q s).cell A) (p.cell A) ∧
      m.IsTag P (fun s ↦ (q s).cell Aᶜ) (p.cell Aᶜ))
    {A : Set T} (hA : MeasurableSet A) :
    m.IsTag P (fun s ↦ (q s).cell A) (p.cell A) := by
  refine (event_induction hD _ h ?_ ?_ ?_ ?_ A hA).1
  · simp only [cell_empty, compl_empty, cell_univ]
    exact ⟨m.isTag_bot _, m.isTag_top _⟩
  · exact fun B _ hb ↦ by simpa using hb.symm

  · rintro B C hB hC ⟨hb, hb'⟩ ⟨hc, hc'⟩
    simp only [cell_union _ hB hC, compl_union, cell_inter _ hB.compl hC.compl]
    exact ⟨hb.sup hc, hb'.inf hc'⟩
  · intro u hu hm h
    let := Ranked.metricSpace β
    let := Ranked.metricSpace γ
    have h₁ := p.tendsto_cell_iUnion hu hm
    have h₂ s := (q s).tendsto_cell_iUnion hu hm
    exact ⟨m.isTag_limit P (fun i ↦ (h i).1) (.of_forall h₂) h₁,
      m.isTag_limit P (fun i ↦ (h i).2)
        (.of_forall fun s ↦ (q s).tendsto_cell_compl hu (.iUnion hu) (h₂ s))
        (p.tendsto_cell_compl hu (.iUnion hu) h₁)⟩


theorem isTag_tensor (n : Meter β T) (hj : (m.onLeft P).Joint (n.onRight P))
    {A : Set (S × T)} (hA : MeasurableSet A) :
    m.IsTag P (fun s ↦ n.cell (Prod.mk s ⁻¹' A)) ((m.tensor n P).cell A) := by
  classical
  let q (s : S) := n.map (Prod.mk s) (measurable_const.prodMk measurable_id)
  let H D := m.IsTag P (fun s ↦ (q s).cell D) ((m.tensor n P).cell D)
  have hL {D} (hd : MeasurableSet D) : H (Prod.fst ⁻¹' D) := by
    unfold H tensor
    rw [← cell_fst _ hd, hj.fst_prod]
    refine (m.isTag_plate P hd).congr (.of_forall fun s ↦ ?_)
    dsimp only [q]
    rw [cell_map _ (measurable_fst hd)]
    change _ = n.cell {_t | s ∈ D}
    by_cases hs : s ∈ D <;> simp [hs]
  have hR {D} (hd : MeasurableSet D) : H (Prod.snd ⁻¹' D) := by
    unfold H tensor
    rw [← cell_snd _ hd, hj.snd_prod, cell_onRight]
    refine (m.isTag_const P _).congr (.of_forall fun s ↦ ?_)
    symm
    exact cell_map n (measurable_snd hd)
  refine (m.isTag_kernel_of_generateFrom P _ q generateFrom_prod_cylinders ?_ hA).congr
    (.of_forall fun _ ↦ cell_map _ hA)
  rintro _ (⟨B,hB,rfl⟩ | ⟨B,hB,rfl⟩)
  · exact ⟨hL hB, hL hB.compl⟩
  · exact ⟨hR hB, hR hB.compl⟩

end OAI.NumberTheory.Langlands.Meter
