module

public import OAI.NumberTheory.Langlands.Meter.TagMap

/-!
# Taking independent tags successively
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.Meter

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α]
  {β : Type*} [Lattice β] [BoundedOrder β] [Ranked β]
  {δ : Type*} [Lattice δ] [BoundedOrder δ] [Ranked δ]
  {η : Type*} [Lattice η] [BoundedOrder η] [Ranked η]
  {ω : Type*} [Lattice ω] [BoundedOrder ω] [Ranked ω]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

open _root_.Topology Filter

variable (m : Meter α S) (n : Meter β T)
  (P : IndepPair β δ η) (Q : IndepPair α η ω)

/-- Inner tags exist (a.e.) and themselves have a tag. -/
def Nested (x : S × T → δ) (a : ω) : Prop :=
  ∃ y : S → η, (∀ᵐ s ∂m.measure, n.IsTag P (fun t ↦ x (s,t)) (y s)) ∧
    m.IsTag Q y a

theorem nested_const (d : δ) :
    m.Nested n P Q (fun _ ↦ d) (Q.right (P.right d)) :=
  ⟨_, .of_forall fun _ ↦ n.isTag_const P d, m.isTag_const ..⟩

theorem nested_snd {u : T → δ} {e} (h : n.IsTag P u e) :
    m.Nested n P Q (fun p ↦ u p.2) (Q.right e) :=
  ⟨_, .of_forall fun _ ↦ h, m.isTag_const ..⟩

theorem nested_fst {u : S → δ} {a} (h : m.IsTag Q (fun s ↦ P.right (u s)) a) :
    m.Nested n P Q (fun p ↦ u p.1) a :=
  ⟨_, .of_forall fun s ↦ n.isTag_const P (u s), h⟩

namespace Nested

variable {m n P Q} {x z : S × T → δ} {a b : ω}

theorem sup (hx : m.Nested n P Q x a) (hz : m.Nested n P Q z b) :
    m.Nested n P Q (fun t ↦ x t ⊔ z t) (a ⊔ b) := by
  obtain ⟨u,hu,ha⟩ := hx
  obtain ⟨v,hv,hb⟩ := hz
  exact ⟨_, (hu.and hv).mono (fun _ h ↦ h.1.sup h.2), ha.sup hb⟩

theorem inf (hx : m.Nested n P Q x a) (hz : m.Nested n P Q z b) :
    m.Nested n P Q (fun t ↦ x t ⊓ z t) (a ⊓ b) := by
  obtain ⟨u,hu,ha⟩ := hx
  obtain ⟨v,hv,hb⟩ := hz
  exact ⟨_, (hu.and hv).mono (fun _ h ↦ h.1.inf h.2), ha.inf hb⟩

theorem isTag_tag (hx : m.Nested n P Q x a) :
    m.IsTag Q (fun s ↦ n.tag P (fun t ↦ x (s,t))) a := by
  obtain ⟨u,hu,ha⟩ := hx
  exact ha.congr (hu.mono fun _ h ↦ h.tag_eq.symm)

theorem limit [RankCC η] [RankCC ω]
    [MetricSpace δ] [RankMetric δ] [MetricSpace ω] [RankMetric ω]
    {u : ℕ → S × T → δ} {v : ℕ → ω}
    (h : ∀ i, m.Nested n P Q (u i) (v i))
    (hu : ∀ᵐ t ∂(m.measure.prod n.measure), Tendsto (fun i ↦ u i t) atTop (𝓝 (x t)))
    (hv : Tendsto v atTop (𝓝 a)) :
    m.Nested n P Q x a := by
  let := Ranked.metricSpace η
  choose w hw hwv using h
  let y s := n.tag P (fun t ↦ x (s,t))
  have hs : ∀ᵐ s ∂m.measure, n.IsTag P (fun t ↦ x (s,t)) (y s) ∧
      Tendsto (fun i ↦ w i s) atTop (𝓝 (y s)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hu, eventually_countable_forall.mpr hw] with s hs hw
    have h := n.isTag_tag P
      (aestronglyMeasurable_of_tendsto_ae _ (fun i ↦ (hw i).measurable) hs)
    exact ⟨h,h.tendsto hw hs⟩
  have hy := aestronglyMeasurable_of_tendsto_ae _ (fun i ↦ (hwv i).measurable)
    (hs.mono fun _ h ↦ h.2)
  have ha := m.isTag_tag Q hy
  exact ⟨_, hs.mono (fun _ h ↦ h.1),
    tendsto_nhds_unique (ha.tendsto hwv (hs.mono fun _ h ↦ h.2)) hv ▸ ha⟩

end Nested

variable {γ : Type*} [Lattice γ] [BoundedOrder γ] [Ranked γ]
  {χ : Type*} [Lattice χ] [BoundedOrder χ] [Ranked χ]
  [RankCC η] [RankCC ω]
  {m n} {R : IndepPair α β γ} {L : IndepPair γ δ χ}
  (hj : (m.onLeft R).Joint (n.onRight R)) (F : RankHom χ ω)
  (hF : ∀ u v d, F (L.rect (R.rect u v) d) = Q.rect u (P.rect v d))

include hj hF

/-- A tag taken over the joint label factors through nested tags.
The associativity identification `F` is allowed to be just an embedding
(or even non-injective). -/
theorem IsTag.nested {x : S × T → δ} {a} (hx : (m.tensor n R).IsTag L x a) :
    m.Nested n P Q x (F a) := by
  classical
  let := Ranked.metricSpace δ
  let := Ranked.metricSpace χ
  let := Ranked.metricSpace ω
  refine isTag_induction generateFrom_prod_cylinders (fun x a ↦ m.Nested n P Q x (F a))
    ?_ ?_ ?_ ?_ ?_ hx
  · intro _ _ _ _ h k; rw [SupHomClass.map_sup]; exact h.sup k
  · intro _ _ _ _ h k; rw [InfHomClass.map_inf]; exact h.inf k
  · intro d
    have e : F (L.right d) = Q.right (P.right d) := by simpa using hF ⊤ ⊤ d
    rw [e]
    exact nested_const ..
  · intro s hs
    -- Generator closed under complement
    let t := {s : Set (S × T) | ∃ a, MeasurableSet a ∧ Prod.fst ⁻¹' a = s} ∪
      {s | ∃ b, MeasurableSet b ∧ Prod.snd ⁻¹' b = s}
    have h : s ∈ t := by
      rcases hs with h|⟨a,ha,e⟩|⟨b,hb,e⟩
      · exact h
      · exact .inl ⟨_,ha.compl, by rw [preimage_compl,e,compl_compl]⟩
      · exact .inr ⟨_,hb.compl, by rw [preimage_compl,e,compl_compl]⟩
    rw [cell_onLeft,tensor]
    clear hs
    rcases h with ⟨a,ha,rfl⟩|⟨b,hb,rfl⟩
    · have e : F (L.left (R.left (m.cell a))) = Q.left (m.cell a) := by
        simpa using hF (m.cell a) ⊤ ⊤
      let u := a.piecewise (fun _ ↦ (⊤ : δ)) (fun _ ↦ ⊥)
      rw [← cell_fst _ ha, hj.fst_prod, cell_onLeft, e,
        show (Prod.fst ⁻¹' a).piecewise (fun _ ↦ ⊤) (fun _ ↦ ⊥) =
          fun p : S × T ↦ u p.1 by funext p; by_cases p.1 ∈ a <;> simp [u, *]]
      exact nested_fst _ _ _ _ ((m.isTag_plate Q ha).congr
        (.of_forall fun s ↦ by by_cases s ∈ a <;> simp [u, *]))
    · have e : F (L.left (R.right (n.cell b))) = Q.right (P.left (n.cell b)) := by
        simpa using hF ⊤ (n.cell b) ⊤
      let u := b.piecewise (fun _ ↦ (⊤ : δ)) (fun _ ↦ ⊥)
      rw [← cell_snd _ hb, hj.snd_prod, cell_onRight, e,
        show (Prod.snd ⁻¹' b).piecewise (fun _ ↦ ⊤) (fun _ ↦ ⊥) =
          fun p : S × T ↦ u p.2 by funext p; by_cases p.2 ∈ b <;> simp [u, *]]
      exact nested_snd _ _ _ _ (n.isTag_plate P hb)
  · intro _ _ _ _ h ht hb
    rw [measure_tensor hj] at ht
    exact Nested.limit h ht ((F.continuous.tendsto _).comp hb)

theorem tag_tag [MetricSpace δ] [RankMetric δ] [RankCC χ] {x : S × T → δ}
    (hx : AEStronglyMeasurable x (m.measure.prod n.measure)) :
    m.tag Q (fun s ↦ n.tag P (fun t ↦ x (s,t))) = F ((m.tensor n R).tag L x) := by
  rw [← measure_tensor hj] at hx
  exact (((m.tensor n R).isTag_tag L hx).nested P Q hj F hF).isTag_tag.tag_eq

end OAI.NumberTheory.Langlands.Meter
