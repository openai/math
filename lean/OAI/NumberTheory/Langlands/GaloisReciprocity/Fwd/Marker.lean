module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Cheap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Probe.ProbeBasic
public import OAI.NumberTheory.Langlands.PartialRankMono

/-!
# Marker conversion and fee helpers
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

theorem Paid.mono {A : R.Bundle} {V : A.Cut} {x y : ℝ} (h : Paid A V x)
    (hle : x ≤ y) : Paid A V y :=
  le_trans h (by exact_mod_cast hle)

namespace SlotTape

theorem Offer.mono {s : Set X} {e e' f f'} (h : t.Offer B s e f)
    (he : e ≤ e') (hf : f ≤ f') : t.Offer B s e' f' := by
  obtain ⟨V,hV,h₁,h₂⟩ := h
  exact ⟨V,hV,h₁.trans he,h₂.mono hf⟩

theorem Efficient.mono {s : Set X} {ε ε' : ℝ} {i} (h : t.Efficient σ q s ε i)
    (he : ε ≤ ε') : t.Efficient σ q s ε' i :=
  Offer.mono h (mul_le_mul_of_nonneg_right he (q.high i).mass_pos.le)
    (mul_le_mul_of_nonneg_right (by gcongr) (q.beta_pos i).le)

private theorem exp_small (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℤ in atTop, M * Real.exp ((-n : ℤ) : ℝ) ≤ ε := by
  have h : Tendsto (fun n : ℤ => M * Real.exp (-(n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_intCast_atTop_atTop).const_mul M
  simpa only [Int.cast_neg] using h.eventually (ge_mem_nhds he)

theorem UniformCheap.cheap (h : t.UniformCheap σ q) (v : q.Valid) : t.Cheap σ q where
  scalar hr hb ε he := by
    obtain ⟨M, hm⟩ := h.scalar hr hb
    filter_upwards [exp_small M he] with n hn
    rw [← Int.cast_neg]
    exact (hm _).mono hn
  left hr hb hs ε he := by
    obtain ⟨M, hm⟩ := h.marker hr hb hs ε he
    filter_upwards [(exp_small M he).filter_mono v.large] with n hn
    rw [← Int.cast_neg]
    exact (hm _).mono le_rfl hn
  right hr hb hs ε he := by
    obtain ⟨M, hm⟩ := h.marker hr hb hs ε he
    exact ⟨M, .of_forall hm⟩
  efficient hs ε he := v.eventually ((h.efficient hs ε he).mono fun _ hn => .of_forall hn)

variable {Y : Type} [MeasurableSpace Y] (f : X → Y) (hf : Measurable f)

/-- Apply a measurable function to the markers. -/
def map (t : SlotTape R L X) (f : X → Y) (hf : Measurable f) : SlotTape R L Y where
  toSlotScalar := t.toSlotScalar
  mark B := (t.mark B).map f hf

@[simp] theorem scalar_map (t : SlotTape R L X) : (t.map f hf).toSlotScalar = t.toSlotScalar := rfl

theorem mark_map (t : SlotTape R L X) (B : Box L) : (t.map f hf).mark B = (t.mark B).map f hf := rfl

theorem reads_map :
    (t.map f hf).Reads U p j B C r ↔ t.Reads U p j B C r :=
  ⟨fun h => ⟨h.toLens,h.mem,h.src,h.tgt⟩, fun h => ⟨h.toLens,h.mem,h.src,h.tgt⟩⟩

theorem Valid.markAt_map (v : t.Valid P U σ) (hp : p ∈ U) (hb : B.mass < t.width)
    (hr : 0 < r) :
    (t.map f hf).markAt P p r B = (t.markAt P p r B).map f hf :=
  (v.specializes hp hb hr).image_map ..

theorem Valid.lensPair_map (v : t.Valid P U σ) (h : t.Reads U p j B C r) :
    (t.map f hf).lensPair P p r B C =
      (t.lensPair P p r B C).map (Prod.map f f) (hf.prodMap hf) := by
  unfold lensPair
  rw [v.markAt_map f hf h.mem h.src h.pos, v.markAt_map f hf h.mem h.tgt h.pos]
  exact (v.fits h).pair_map ..

theorem Valid.map (v : t.Valid P U σ) : (t.map f hf).Valid P U (σ.map f) where
  toRich := v.toRich
  prob := by
    have := v.prob
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  carrier hb := (PMeter.carrier_map _ f hf).trans (v.carrier hb)
  law hb := (PMeter.law_map _ f hf).trans (congrArg (Measure.map f) (v.law hb))
  mark_mono h hb := PMeter.map_mono (v.mark_mono h hb) f hf
  specializes hp hb hr := (v.specializes hp hb hr).map f hf
  fits h := by
    rw [reads_map] at h
    rw [v.markAt_map f hf h.mem h.src h.pos, v.markAt_map f hf h.mem h.tgt h.pos]
    exact ((v.fits h).map_left ..).map_right ..

theorem Projects.map {t' : SlotTape R L X} {g : Mor t.base.gen t'.base.gen}
    (h : t.Projects t' g) : (t.map f hf).Projects (t'.map f hf) g where
  toProjects := h.toProjects
  push_cell hb s := by
    rw [mark_map, mark_map]
    by_cases hs : MeasurableSet s
    · rw [PMeter.cell_map _ hs, PMeter.cell_map _ hs]
      exact h.push_cell hb _
    · rw [PMeter.cell_not_meas _ hs, PMeter.cell_not_meas _ hs]
      simpa only [PMeter.cell_empty] using! h.push_cell hb ∅

theorem _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTower.map {T : ℕ → SlotTape R L X}
    (v : SlotTower P U T σ) : SlotTower P U (fun n => (T n).map f hf) (σ.map f) where
  valid n := (v.valid n).map ..
  width := v.width
  mult := v.mult
  projects h := by obtain ⟨g,hg⟩ := v.projects h; exact ⟨g,hg.map ..⟩

theorem offer_map {s} (hs : MeasurableSet s) {e d} :
    (t.map f hf).Offer B s e d ↔ t.Offer B (f ⁻¹' s) e d := by
  unfold Offer
  rw [mark_map, PMeter.cell_map _ hs]
  rfl

theorem efficient_map {s} (hs : MeasurableSet s) {ε i} :
    (t.map f hf).Efficient (σ.map f) q s ε i ↔ t.Efficient σ q (f ⁻¹' s) ε i := by
  unfold Efficient
  rw [offer_map _ _ hs, Measure.real, Measure.map_apply hf hs]
  rfl

theorem Cheap.map (h : t.Cheap σ q) : (t.map f hf).Cheap (σ.map f) q where
  scalar := h.scalar
  left hr hb hs := by simpa only [offer_map _ _ hs] using h.left hr hb (hf hs)
  right hr hb hs := by simpa only [offer_map _ _ hs] using h.right hr hb (hf hs)
  efficient hs := by simpa only [efficient_map _ _ hs] using h.efficient (hf hs)

theorem UniformCheap.map (h : t.UniformCheap σ q) : (t.map f hf).UniformCheap (σ.map f) q where
  scalar := h.scalar
  marker hr hb hs := by simpa only [offer_map _ _ hs] using h.marker hr hb (hf hs)
  efficient hs := by simpa only [efficient_map _ _ hs] using h.efficient (hf hs)

end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
