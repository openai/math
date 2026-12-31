module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Sparse
public import OAI.NumberTheory.Langlands.UFrame.Strong

/-!
# Common good bins

Paper 8, `con:packet-tangent`: we want one physical bin sequence realizing
many tangent metrics, while also making edge-penalties (such as height) small. Use a
joint-limit filter refining the physical filter and computing likely outcomes over edge
choice (allowed unbounded coverage range). To realize it on the same index type, use a
strong physical ultrafilter.

See `eventually_covers`, `tendsto_sum_edge`, `choose`, `choose_countable`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bins

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {I : Type*}

theorem Covers.mono {b : Bins} {R S : ℝ} (h : b.Covers S) (le : R ≤ S) : b.Covers R :=
  ⟨le.trans_lt h.1, h.2.trans (neg_le_neg le)⟩

/-- Joint-limit filter. -/
def random (U : UFrame I) : Filter (I × Bins) where
  sets := {s | ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ η : ℝ≥0∞, 0 < η ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in U.f,
      ∃ (R : ℝ) (p : ℝ → ℝ≥0∞), AEMeasurable p volume ∧ (∫⁻ x, p x) < ε ∧
        ∀ b : Bins, b.mesh = d → b.Covers R → (∑ j, p (b.edge j)) < η → (i, b) ∈ s}
  univ_sets := by
    simp only [mem_ofPred_eq]
    exact Eventually.of_forall fun _ => ⟨1, zero_lt_one, fun _ he => Eventually.of_forall
      fun _ => ⟨0, fun _ => 0, aemeasurable_const, by simpa using he,
        fun _ _ _ _ => mem_univ _⟩⟩
  sets_of_superset := by
    simp only [mem_ofPred_eq]
    intro s t h hst
    filter_upwards [h] with d hd
    obtain ⟨η, hη, h⟩ := hd
    refine ⟨η, hη, fun ε he => ?_⟩
    filter_upwards [h ε he] with i hi
    obtain ⟨R, p, hp, hc, hg⟩ := hi
    exact ⟨R, p, hp, hc, fun b m r l => hst (hg b m r l)⟩
  inter_sets := by
    simp only [mem_ofPred_eq]
    intro s t hs ht
    filter_upwards [hs, ht] with d h g
    obtain ⟨η, hη, h⟩ := h
    obtain ⟨θ, hθ, g⟩ := g
    refine ⟨min η θ, lt_min hη hθ, fun ε he => ?_⟩
    have he' : 0 < ε/2 := ENNReal.half_pos he.ne'
    filter_upwards [h _ he', g _ he'] with i hi gi
    obtain ⟨R, p, hp, hc, hg⟩ := hi
    obtain ⟨S, q, hq, hc', hg'⟩ := gi
    refine ⟨max R S, fun x => p x + q x, hp.add hq, ?_, ?_⟩
    · rw [lintegral_add_left' hp]
      exact (ENNReal.add_lt_add hc hc').trans_eq (ENNReal.add_halves _)
    · intro b m r l
      rw [Finset.sum_add_distrib, lt_min_iff] at l
      exact ⟨hg b m (r.mono (le_max_left ..)) ((le_self_add).trans_lt l.1),
        hg' b m (r.mono (le_max_right ..)) ((le_add_self).trans_lt l.2)⟩

variable {U : UFrame I} {P : I × Bins → Prop}

theorem eventually_random :
    (∀ᶠ i in random U, P i) ↔
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ η : ℝ≥0∞, 0 < η ∧
        ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in U.f,
          ∃ (R : ℝ) (p : ℝ → ℝ≥0∞), AEMeasurable p volume ∧ (∫⁻ x, p x) < ε ∧
            ∀ b : Bins, b.mesh = d → b.Covers R → (∑ j, p (b.edge j)) < η → P (i, b) :=
  Iff.rfl

theorem eventually_exists (h : ∀ᶠ i in random U, P i) : ∀ᶠ i in U.f, ∃ b, P (i, b) := by
  obtain ⟨d, hd, η, hη, h⟩ := ((eventually_mem_nhdsWithin).and (eventually_random.mp h)).exists
  have hd' : 0 < d := hd
  filter_upwards [h _ (ENNReal.mul_pos hη.ne' (ENNReal.ofReal_pos.mpr hd').ne')] with i hi
  obtain ⟨R, p, hp, hc, hg⟩ := hi
  obtain ⟨b, m, r, l⟩ := exists_sparse hp hd' hc R
  exact ⟨b, hg b m r l⟩

instance : (random U).NeBot := by
  refine ⟨fun h => ?_⟩
  have hn := empty_mem_iff_bot.mpr h
  obtain ⟨_, _, hf⟩ := (eventually_exists (U := U) (P := fun _ => False) hn).exists
  exact hf

theorem eventually_random_of_forall
    (h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ i in U.f, ∃ R : ℝ,
      ∀ b : Bins, b.mesh = d → b.Covers R → P (i, b)) : ∀ᶠ i in random U, P i :=
  eventually_random.mpr (h.mono fun _ hi => ⟨1, zero_lt_one, fun _ he =>
    hi.mono fun _ ⟨R, hR⟩ => ⟨R, fun _ => 0, aemeasurable_const, by simpa using he,
      fun _ m r _ => hR _ m r⟩⟩)

variable (U) in
theorem tendsto_fst : Tendsto Prod.fst (random U) U.f := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  apply eventually_random_of_forall
  exact Eventually.of_forall fun _ => (eventually_mem_set.mpr hs).mono fun _ hi =>
    ⟨0, fun _ _ _ => hi⟩

variable (U) in
theorem tendsto_mesh : Tendsto (fun i => i.2.mesh) (random U) (𝓝 0) := by
  apply tendsto_iff_forall_eventually_mem.mpr
  intro s hs
  apply eventually_random_of_forall
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with d hd
  exact Eventually.of_forall fun _ => ⟨0, fun b m _ => show b.mesh ∈ s from m.symm ▸ hd⟩

variable (U) in
theorem eventually_covers (R : I → ℝ) : ∀ᶠ i in random U, i.2.Covers (R i.1) :=
  eventually_random_of_forall (Eventually.of_forall fun _ =>
    Eventually.of_forall fun i => ⟨R i, fun _ _ h => h⟩)

theorem tendsto_sum_edge (p : I → ℝ → ℝ≥0∞)
    (hm : ∀ᶠ i in U.f, AEMeasurable (p i) volume)
    (hp : Tendsto (fun i => ∫⁻ x, p i x) U.f (𝓝 0)) :
    Tendsto (fun i => ∑ j, p i.1 (i.2.edge j)) (random U) (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun e he => (not_lt_of_ge bot_le he).elim, fun η hη => ?_⟩
  refine eventually_random.mpr (Eventually.of_forall fun _ => ⟨η, hη, fun ε he => ?_⟩)
  filter_upwards [hm, hp.eventually (gt_mem_nhds he)] with i hm hp
  exact ⟨0, p i, hm, hp, fun _ _ _ h => h⟩

variable {K : Type*}

/-- Realize many good binning properties simultaneously on the physical index. -/
theorem choose (hu : U.Strong K) (Q : K → I × Bins → Prop)
    (hq : ∀ k, ∀ᶠ i in random U, Q k i) :
    ∃ B : I → Bins, ∀ k, ∀ᶠ i in U.f, Q k (i, B i) :=
  hu.saturation (P := fun i k b => Q k (i, b)) (fun s =>
    eventually_exists (P := fun j => ∀ k ∈ s, Q k j) ((eventually_all_finset s).mpr
      (fun k _ => hq k)))

/-- Realize many good binning profiles specified up to countably generated filters
(e.g. pullbacks of neighborhood filters via requested tests). -/
theorem choose_countable (hu : U.Strong (K × ℕ)) (f : K → Filter (I × Bins))
    [∀ k, (f k).IsCountablyGenerated] (hf : ∀ k, random U ≤ f k) :
    ∃ B : I → Bins, ∀ k, Tendsto (fun i => (i, B i)) U.f (f k) := by
  choose basis hb using fun k => (f k).exists_antitone_basis
  obtain ⟨B, h⟩ := choose hu (fun kn i => i ∈ basis kn.1 kn.2) (fun kn =>
    hf _ ((hb kn.1).mem kn.2))
  exact ⟨B, fun k => (hb k).toHasBasis.tendsto_right_iff.mpr fun n _ => h (k, n)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bins
