module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.PrincipalParts

/-!
# Extend from one compact region
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

lemma compact_bound {X : Type*} [TopologicalSpace X] {f : X → ℝ} {u : Set X}
    (hc : IsCompact u) (hf : ContinuousOn f u) : ∃ C > 0, ∀ x ∈ u, f x ≤ C := by
  obtain ⟨C,hC⟩ := (hc.image_of_continuousOn hf).bddAbove
  exact ⟨max 1 C, by positivity, fun _ hx => (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)⟩

lemma Weight.size_sub {X : Type} (w : Weight X) (f g : X → ℂ) (x : X) :
    w.size (f - g) x ≤ w.size f x + w.size g x := by
  rw [size, size, size, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_sub_le ..) (w.pos x).le

namespace Line

variable [IsSurface S] [CompactSpace S] {L : Line S} {k u : Set S} {e : S → ℂ}

lemma bound_frame (hk : IsCompact k) (he : ∀ x ∈ k, L.Frame e x) :
    ∃ C > 0, ∀ x ∈ k, L.ink.size e x ≤ C :=
  compact_bound hk fun x hx => (he x hx).ink_cont.continuousWithinAt

lemma bound_inv (hk : IsCompact k) (he : ∀ x ∈ k, L.Frame e x) :
    ∃ C > 0, ∀ x ∈ k, (L.ink.size e x)⁻¹ ≤ C :=
  compact_bound hk fun x hx =>
    ((he x hx).ink_cont.inv₀ (L.ink.size_pos (he x hx).2).ne').continuousWithinAt

lemma Clear.graft (h : L.Clear) (hk : IsClosed k) (hu : IsOpen u) (hku : k ⊆ u) :
    ∃ C > 0, ∀ B ≥ (0 : ℝ), ∀ s, (∀ x ∈ u \ k, L.Regular s x ∧ L.ink.size s x ≤ B) →
      ∃ t, (∀ x ∈ k, L.Regular (t - s) x ∧ L.ink.size (t - s) x ≤ C * B) ∧
        ∀ x ∉ k, L.Regular t x ∧ L.ink.size t x ≤ C * B := by
  obtain ⟨r,c,o⟩ := cutoff hk hu hku
  obtain ⟨D,hD,hb⟩ := compact_bound isCompact_univ
    (fun _ _ => (barr_size_cont (Eventually.of_forall c.soft)).continuousWithinAt)
  obtain ⟨C,hC,hsolve⟩ := L.bounded_solve
  refine ⟨1 + C * D, by positivity, fun B hB s hs => ?_⟩
  let a := barr r * s
  have main (x : S) : (L.Clean a x ∧ L.dye.size a x ≤ D * B) ∧
      (x ∈ k → L.Draw (r * s - s) a x) ∧
      (x ∉ k → L.Draw (r * s) a x ∧ L.ink.size (r * s) x ≤ B) := by
    by_cases hx : x ∈ u \ k
    · have hd := (hs x hx).1.color (Eventually.of_forall c.soft)
      refine ⟨⟨hd.clean, ?_⟩, fun h => (hx.2 h).elim, fun _ => ⟨hd,?_⟩⟩
      · rw [show a = barr r * s from rfl, dye_mul]
        exact mul_le_mul (hb x trivial) (hs x hx).2 (L.ink.nonneg ..) hD.le
      · rw [Weight.size_mul]
        exact (mul_le_of_le_one_left (L.ink.nonneg ..) (c.bound x)).trans (hs x hx).2
    have off (hn : x ∉ k) := c.off (fun hm => hx ⟨hm,hn⟩)
    have hr : HolAt r x := by
      by_cases h : x ∈ k
      · exact hol_congr hol_const (o x h).symm
      exact hol_congr hol_const (off h).symm
    have hz : a =ᶠ[𝓝 x] 0 := (barr_ev_zero hr).mono fun _ hy => by simp [a,hy]
    have hd : L.Draw 0 a x := draw_zero.congr (.refl ..) hz.symm
    refine ⟨⟨hd.clean, ?_⟩, fun h => hd.congr ((o x h).mono fun _ hy => by simp [hy]) (.refl ..),
      fun h => ⟨hd.congr ((off h).mono fun _ hy => by simp [hy]) (.refl ..),?_⟩⟩
    · rw [Weight.size_zero _ hz.eq_of_nhds]; positivity
    · simpa [Weight.size,(off h).eq_of_nhds]
  obtain ⟨f,hf,bf⟩ := hsolve a (h a (fun x => (main x).1.1)) _ (by positivity)
    (fun x => (main x).1.2)
  rw [add_mul, one_mul, mul_assoc C]
  refine ⟨r*s - f, fun x hx => ?_, fun x hx =>
    ⟨((main x).2.2 hx).1.diff (hf x), (L.ink.size_sub ..).trans
      (add_le_add ((main x).2.2 hx).2 (bf x))⟩⟩
  rw [sub_right_comm]
  refine ⟨((main x).2.1 hx).diff (hf x), (L.ink.size_sub ..).trans (add_le_add ?_ (bf x))⟩
  simpa [Weight.size,(o x hx).eq_of_nhds]

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
