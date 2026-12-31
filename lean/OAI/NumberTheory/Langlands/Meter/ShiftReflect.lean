module

public import OAI.NumberTheory.Langlands.Meter.MulJoint
public import OAI.NumberTheory.Langlands.Meter.Law
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Detecting convergence of shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Meter


open Filter Topology MeasureTheory

variable {α : Type*} [Lattice α] [BoundedOrder α] [Ranked α] [MetricSpace α]
  [RankMetric α] [Nontrivial α]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- If the translates converge cell-by-cell to a translate then the shifts converge.
Does not require continuity of translation of a meter at arbitrary shifts. -/
theorem tendsto_of_shift_cell {I : Type*} (u : Meter α G) {f : I → G} {l : Filter I} {g : G}
    (h : ∀ s, Tendsto (fun i => (u.shift (f i)).cell s) l (𝓝 ((u.shift g).cell s))) :
    Tendsto f l (𝓝 g) := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (μ := (u.shift g).measure) (NeZero.ne _)
  intro M hM
  have hc : Tendsto (fun z : G × G => g * z.1⁻¹ * z.2)
      (𝓝 x ×ˢ 𝓝 x) (𝓝 g) := by
    rw [← nhds_prod_eq]
    simpa [mul_assoc] using! (continuous_const (y := g) |>.mul continuous_fst.inv
      |>.mul continuous_snd).tendsto (x,x)
  obtain ⟨r, hr, s, hs, hsub⟩ := mem_prod_iff.mp (hc hM)
  obtain ⟨w, hws, wo, hxw⟩ := mem_nhds_iff.mp (inter_mem hr hs)
  have hm : MeasurableSet w := wo.measurableSet
  let p := (u.shift g).cell w
  have hp : p ≠ ⊥ := mt ((u.shift g).cell_eq_bot_iff hm).mp
    ((Measure.mem_support_iff_forall _).mp hx w (wo.mem_nhds hxw)).ne'
  have := RankMetric.topologicalLattice α
  have lim : Tendsto (fun i => p ⊓ (u.shift (f i)).cell w) l (𝓝 (p ⊓ p)) :=
    tendsto_const_nhds.inf_nhds (h w)
  change ∀ᶠ i in l, f i ∈ M
  filter_upwards [lim.eventually_ne (by rwa [inf_idem])] with i hi
  change (u.shift g).cell w ⊓ _ ≠ ⊥ at hi
  have m (a : G) : MeasurableSet ((· * a) ⁻¹' w) := (measurable_id.mul_const a) hm
  rw [shift, cell_map _ hm, shift, cell_map _ hm, ← u.cell_inter (m _) (m _)] at hi
  have ov : (((· * g) ⁻¹' w) ∩ ((· * f i) ⁻¹' w)).Nonempty := by
    by_contra! e
    rw [e, cell_empty] at hi
    contradiction
  obtain ⟨y, h₁, h₂⟩ := ov
  have : g * (y * g)⁻¹ * (y * f i) ∈ M := hsub (a := (y * g, y * f i)) ⟨(hws h₁).1, (hws h₂).2⟩
  simpa [mul_assoc] using this

end OAI.NumberTheory.Langlands.Meter
