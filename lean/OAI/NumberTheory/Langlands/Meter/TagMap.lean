module

public import OAI.NumberTheory.Langlands.Meter.TagOps
public import OAI.NumberTheory.Langlands.Meter.Read
public import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Naturality of tags
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

open _root_.Topology Filter
open scoped RankMetric

variable {m : Meter α S} {P : IndepPair α β γ}
  {x : S → β} {a : γ}

theorem Read.isTag {n : Meter α T} {p} (h : n.Read m p) (hx : m.IsTag P x a) :
    n.IsTag P (fun t ↦ x (p t)) a := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  obtain ⟨f,hf,ha⟩ := isTag_iff.mp hx
  refine isTag_iff.mpr ⟨fun i ↦ (f i).comp p h.measurable, h.ae hf, ha.congr fun i ↦ ?_⟩
  have ht := fun b (_ : b ∈ (f i).range) ↦ h.measurable ((f i).measurableSet_fiber b)
  have hu : ⋃ b ∈ (f i).range, p ⁻¹' (f i ⁻¹' {b}) = univ := by
    rw [← preimage_iUnion₂, fiber_cover, preimage_univ]
  rw [n.simpleTag_partition P ((f i).comp p h.measurable) ht hu id (fun _ _ _ ht ↦ ht)]
  exact Finset.sup_congr rfl fun b _ ↦ by rw [h.cell_eq ((f i).measurableSet_fiber b)]; rfl

theorem Read.tag [MetricSpace β] [RankMetric β] [RankCC γ]
    {n : Meter α T} {p} (h : n.Read m p) (hx : AEStronglyMeasurable x m.measure)
    (P : IndepPair α β γ) :
    n.tag P (fun t ↦ x (p t)) = m.tag P x :=
  (h.isTag (m.isTag_tag P hx)).tag_eq

section Naturality

variable {α' : Type*} [Lattice α'] [BoundedOrder α'] [Ranked α']
  {β' : Type*} [Lattice β'] [BoundedOrder β'] [Ranked β']
  {γ' : Type*} [Lattice γ'] [BoundedOrder γ'] [Ranked γ']

variable {n : Meter α' S} {Q : IndepPair α' β' γ'}

section

variable [MetricSpace β] [RankMetric β] [MetricSpace γ] [RankMetric γ]
  [MetricSpace β'] [RankMetric β'] [MetricSpace γ'] [RankMetric γ']

theorem IsTag.transfer (hx : m.IsTag P x a)
    (f : β → β') (g : γ → γ') (hf : Continuous f) (hg : Continuous g)
    (hac : n.measure ≪ m.measure)
    (he : ∀ u, g (m.simpleTag P u) = n.simpleTag Q (u.map f)) :
    n.IsTag Q (fun s ↦ f (x s)) (g a) := by
  obtain ⟨u,hu,ha⟩ := isTag_iff.mp hx
  exact isTag_iff.mpr ⟨fun i ↦ (u i).map f,
    (hu.filter_mono hac.ae_le).mono (fun _ h ↦ (hf.tendsto _).comp h),
    ((hg.tendsto _).comp ha).congr (fun _ ↦ he _)⟩

theorem IsTag.transfer_sup (hx : m.IsTag P x a)
    (f : β → β') (g : γ → γ') (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ u v, g (u ⊔ v) = g u ⊔ g v)
    (hac : n.measure ≪ m.measure)
    (he : ∀ s, MeasurableSet s → ∀ b, g (P.rect (m.cell s) b) = Q.rect (n.cell s) (f b)) :
    n.IsTag Q (fun s ↦ f (x s)) (g a) := by
  have hb : g ⊥ = ⊥ := by simpa using he ∅ .empty ⊥
  let G : SupBotHom γ γ' := ⟨⟨g,hs⟩,hb⟩
  apply hx.transfer f g hf hg hac
  intro u
  change G _ = _
  rw [simpleTag_fiber _ _ (u.map f) u f (fun _ ↦ rfl), simpleTag, map_finset_sup]
  exact Finset.sup_congr rfl fun b _ ↦ he _ (u.measurableSet_fiber b) b

end

/-- Naturality for rank homomorphisms (including changes of ambient, cylinders
and transports). -/
theorem IsTag.push (hx : m.IsTag P x a)
    (l : RankHom α α') (r : RankHom β β') (h : RankHom γ γ')
    (he : ∀ u v, h (P.rect u v) = Q.rect (l u) (r v)) :
    (m.push l).IsTag Q (fun s ↦ r (x s)) (h a) := by
  let := Ranked.metricSpace β
  let := Ranked.metricSpace γ
  let := Ranked.metricSpace β'
  let := Ranked.metricSpace γ'
  refine hx.transfer_sup r h r.continuous h.continuous (map_sup h.toBoundedLatticeHom) ?_ (fun s _ ↦ he _)
  rw [measure_push]
  exact fun s hs ↦ by rw [Measure.smul_apply, hs, smul_zero]

end Naturality

theorem IsTag.mem [MetricSpace γ] [RankMetric γ] (hx : m.IsTag P x a)
    {U : Set β} (hu : U.Nonempty) (hmem : ∀ᵐ s ∂m.measure, x s ∈ U)
    {V : Set γ} (hv : IsClosed V) (hb : ⊥ ∈ V) (hs : ∀ a ∈ V, ∀ b ∈ V, a ⊔ b ∈ V)
    (hr : ∀ s, MeasurableSet s → ∀ b ∈ U, P.rect (m.cell s) b ∈ V) :
    a ∈ V := by
  let := Ranked.metricSpace β
  obtain ⟨u,ht,-⟩ := isTag_iff.mp hx
  obtain ⟨δ,-,hδ,hδ'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg he using (fun i (b : β) ↦
    (Metric.infDist_lt_iff hu (x := b)).mp (lt_add_of_pos_right _ (hδ i)))
  let v i := (u i).map (g i)
  have ht' : ∀ᵐ s ∂m.measure, Tendsto (fun i ↦ v i s) atTop (𝓝 (x s)) := by
    filter_upwards [ht,hmem] with s hs hs'
    rw [tendsto_iff_dist_tendsto_zero] at hs ⊢
    have h := (hs.add hδ').add hs
    rw [add_zero,add_zero] at h
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ (dist_triangle _ (u i s) _).trans
      (add_le_add ?_ le_rfl)) h
    rw [dist_comm]
    exact (he i _).le.trans (add_le_add (Metric.infDist_le_dist_of_mem hs') le_rfl)
  apply hv.mem_of_tendsto (hx.tendsto (fun i ↦ m.isTag_simpleTag P (v i)) ht')
  refine .of_forall fun i ↦ ?_
  unfold simpleTag
  refine Finset.sup_induction hb hs ?_
  intro b h
  apply hr _ ((v i).measurableSet_fiber _)
  obtain ⟨s,rfl⟩ := SimpleFunc.mem_range.mp h
  exact hg i _

section Induction

open MeasurableSpace
variable [MetricSpace β] [RankMetric β] [MetricSpace γ] [RankMetric γ]
open Classical

/-- Check lattice operations, constants, plates (generator and complements),
and sequential closedness in tag representation. -/
theorem isTag_induction {C : Set (Set S)} (hC : generateFrom C = ‹MeasurableSpace S›)
    (p : (S → β) → γ → Prop)
    (hsup : ∀ {x y a b}, p x a → p y b → p (fun t ↦ x t ⊔ y t) (a ⊔ b))
    (hinf : ∀ {x y a b}, p x a → p y b → p (fun t ↦ x t ⊓ y t) (a ⊓ b))
    (hconst : ∀ b, p (fun _ ↦ b) (P.right b))
    (hplate : ∀ s, s ∈ C ∨ sᶜ ∈ C →
      p (s.piecewise (fun _ ↦ ⊤) (fun _ ↦ ⊥)) ((m.onLeft P).cell s))
    (hlim : ∀ {x a} {y : ℕ → S → β} {b}, (∀ i, p (y i) (b i)) →
      (∀ᵐ s ∂m.measure, Tendsto (fun i ↦ y i s) atTop (𝓝 (x s))) →
      Tendsto b atTop (𝓝 a) → p x a)
    (hx : m.IsTag P x a) : p x a := by
  let n := m.onLeft P
  let f (s : Set S) := s.piecewise (fun _ ↦ (⊤ : β)) (fun _ ↦ ⊥)
  let q s := p (f s) (n.cell s)
  have hall : ∀ s, MeasurableSet s → q s ∧ q sᶜ := by
    refine event_induction hC _ (fun s hs ↦ ⟨hplate s (.inl hs),
      hplate sᶜ (.inr (by rwa [compl_compl]))⟩) ?_ ?_ ?_ ?_
    · constructor
      · simpa [q,f] using hconst ⊥
      · simpa [q,f] using hconst ⊤
    · intro s _ h; simpa using h.symm
    · intro s t hs ht h k
      unfold q
      rw [cell_union _ hs ht, compl_union, cell_inter _ hs.compl ht.compl,
        show f (s ∪ t) = fun r ↦ f s r ⊔ f t r by
          funext r; by_cases r ∈ s <;> by_cases r ∈ t <;> simp [f, *],
        show f (sᶜ ∩ tᶜ) = fun r ↦ f sᶜ r ⊓ f tᶜ r by
          funext r; by_cases r ∈ s <;> by_cases r ∈ t <;> simp [f, *]]
      exact ⟨hsup h.1 k.1, hinf h.2 k.2⟩
    · intro u hu hm h
      have hstab (t) : ∀ᶠ i in atTop, t ∈ u i ↔ t ∈ ⋃ j, u j := by
        by_cases ht : t ∈ ⋃ j, u j
        · obtain ⟨i,hi⟩ := mem_iUnion.mp ht
          exact (eventually_ge_atTop i).mono fun _ he ↦ iff_of_true (hm he hi) ht
        · exact .of_forall fun i ↦ iff_of_false (fun k ↦ ht (subset_iUnion _ i k)) ht
      have ht := n.tendsto_cell_iUnion hu hm
      refine ⟨hlim (fun i ↦ (h i).1) (.of_forall fun t ↦ tendsto_const_nhds.congr' ?_) ht,
        hlim (fun i ↦ (h i).2) (.of_forall fun t ↦ tendsto_const_nhds.congr' ?_)
          (n.tendsto_cell_compl hu (.iUnion hu) ht)⟩
      · exact (hstab t).mono fun i hi ↦ by
          by_cases ht : t ∈ u i <;> simp only [f,piecewise, ← hi,ht]
      · exact (hstab t).mono fun i hi ↦ by
          by_cases ht : t ∈ u i <;> simp only [f,piecewise,mem_compl_iff, ← hi,ht]
  have hs (v : SimpleFunc S β) : p v (m.simpleTag P v) := by
    induction v using SimpleFunc.induction' with
    | const b =>
      rw [simpleTag_const]
      exact hconst b
    | @pcw v w s hs hv hw =>
      obtain ⟨h,k⟩ := hall s hs
      have eq : (SimpleFunc.piecewise s hs v w : S → β) =
          fun t ↦ (v t ⊓ f s t) ⊔ (w t ⊓ f sᶜ t) := by
        funext t; by_cases t ∈ s <;> simp [f, *]
      rw [eq, (m.isTag_simpleTag P (SimpleFunc.piecewise s hs v w)).unique
        (((m.isTag_simpleTag P v).piecewise (m.isTag_simpleTag P w) hs).congr
          (by simp))]
      exact hsup (hinf hv h) (hinf hw k)
  obtain ⟨u,hu,ha⟩ := isTag_iff.mp hx
  exact hlim (fun i ↦ hs (u i)) hu ha

end Induction

end OAI.NumberTheory.Langlands.Meter
