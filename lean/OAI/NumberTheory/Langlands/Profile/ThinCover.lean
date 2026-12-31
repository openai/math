module

public import OAI.NumberTheory.Langlands.Profile.StrictCover
public import OAI.NumberTheory.Langlands.FiniteOffOne

public section

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup Set Filter Topology _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

lemma thin_cover {μ : Measure (TimeGroup G)} (h : FiniteOffOne μ)
    (x : TimeGroup G) (C b : Profile G)
    (hb : ∀ z, b z = scale x * C (x*z))
    (off : 1 ∉ tsupport b) (ae : ∀ᵐ z ∂μ, ContinuousAt b z)
    {d : ℝ} (hd : (∫ z, b z ∂μ) < d) :
    Integrable b μ ∧ ∃ E : Profile G, Continuous E ∧ 1 ∉ tsupport E ∧ b ≤ E ∧
      (∫ z, E z ∂μ) < d ∧
      ∃ U ∈ 𝓝 ((x,0) : TimeGroup G × ℝ), ∀ A, shadow A ⊆ U → E.Covers (upper A C) := by
  obtain ⟨y,g⟩ := fillsRoofs_continuous b.isRoof_shadow
  have t : ∀ᶠ i in atTop, 1 ∉ tsupport (y i) :=
    (g.eventually_tsupport (U := {1}ᶜ) isClosed_singleton.isOpen_compl (by
      rintro _ ⟨z,hz,rfl⟩ (e : z.1 = 1)
      exact off (e ▸ b.fst_shadow hz))).mono (fun _ u hi => u hi rfl)
  have yb i : b ≤ y i := fun z => (b.le_roof_shadow z).trans (g.le i z)
  obtain ⟨m,mo⟩ := t.exists
  have mi := h.integrable (g.good m) (y m).hasCompactSupport mo
  refine ⟨mi.mono' b.measurable.aestronglyMeasurable
    (.of_forall fun z => by rw [norm_apply]; exact yb m z),?_⟩
  have l : Tendsto (fun i => ∫ z, y i z ∂μ) atTop (𝓝 (∫ z, b z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (y m)
      (.of_forall fun i => (y i).measurable.aestronglyMeasurable)
      ((g.eventually_le m).mono (fun i u => .of_forall fun z => by
        rw [norm_apply]; exact u z))
      mi
      (ae.mono fun z hz => by rw [← b.roof_shadow_eq hz]; exact g.pointwise z)
  obtain ⟨i,off,E⟩ := (t.and (l.eventually (gt_mem_nhds hd))).exists
  refine ⟨y i,g.good i,off,yb i,E,?_⟩
  let V := {p : (TimeGroup G × ℝ) × (TimeGroup G × ℝ) |
    scale p.1.1 * (p.1.2 + p.2.2) < y i (p.1.1⁻¹ * p.2.1)}
  have v : IsOpen V := isOpen_lt (by fun_prop) ((g.good i).comp (by fun_prop))
  have map : MapsTo (fun p => (x⁻¹ * p.1, scale x * p.2)) C.shadow b.shadow :=
    (show MapsTo _ C.subgraph b.subgraph from fun p ⟨hp,h0,h1⟩ => by
      unfold subgraph
      rw [mem_ofPred_eq]
      dsimp only
      rw [hb, mul_inv_cancel_left]
      have s := scale_pos x
      exact ⟨mul_pos s hp, mul_nonneg s.le h0, mul_le_mul_of_nonneg_left h1 s.le⟩
      ).closure (by fun_prop)
  have sub : {(x,0)} ×ˢ C.shadow ⊆ V := by
    rintro ⟨a,c⟩ ⟨rfl : a = (x,0),hc⟩
    simpa only [V,mem_ofPred_eq,zero_add] using g.covers i _ (map hc)
  obtain ⟨U,W,u,-,xu,cw,vs⟩ :=
    generalized_tube_lemma isCompact_singleton C.isRoof_shadow.compact v sub
  refine ⟨U,u.mem_nhds (xu rfl),?_⟩
  intro A s z hz
  obtain ⟨a,ha,c,hc,rfl⟩ := (A.mem_upper _).mp hz
  exact vs (a := (a,c)) ⟨s ha,cw hc⟩

end OAI.NumberTheory.Langlands.Profile
