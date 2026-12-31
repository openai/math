module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Timing.Stopwatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Stroke

/-!
# Neighbor calibration stencil
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Timing

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

open Crystal

/-- Price coefficient per unit slot step. -/
def dial (p : Pkt Z ι) (k : Z) (s : Stroke ι) :=
  s.elim 0 (fun e => e.elim (-((∑ i, p.v (k, i)) + p.a)) (fun i => p.v (k, i)))

variable {p : Pkt Z ι} {α c ε : ℝ} {beat : Z → ℝ}
  (t : Timing p α c ε beat)

lemma dial_le (k : Z) (s : Stroke ι) : dial p k s ≤ t.L := by
  match s with
  | none => exact t.l_pos.le
  | some none =>
      change -((∑ i, p.v (k, i)) + p.a) ≤ _
      refine le_trans ?_ t.l_pos.le
      exact (neg_nonpos.mpr (add_nonneg (Finset.sum_nonneg fun _ _ => p.nonneg _)
        p.pos.le))
  | some (some i) => exact t.shape _

/-- Yearly change in fee (in step units). -/
def gain (p : Pkt Z ι) (beat : Z → ℝ) (s : Stop ι) :=
  if h : s.1 ∈ Z then beat ⟨s.1, h⟩ * dial p ⟨s.1, h⟩ s.2 else 0

@[simp]
lemma gain_here (k : Z) (s : Stroke ι) :
    gain p beat (k, s) = beat k * dial p k s := by simp [gain]

def stencil : Stencil (Z × ι) where
  step := t.step
  pos := t.step_pos
  neighbors := (stops Z).image fun s => (jog beat 0 s, gain p beat s)

lemma fee_neighbor {s : Stop ι} (hs : s ∈ stops Z) :
    (jog beat 0 s, gain p beat s) ∈ t.stencil.neighbors :=
  Finset.mem_image.mpr ⟨s, hs, rfl⟩

lemma dot (k : Z) (s : Stroke ι) (x : Z × ι → ℝ) :
    jog beat 0 (k, s) ⬝ᵥ x = ∑ i, move s 0 (beat k) i * x (k, i) := by
  have curry (j: Z) : Function.curry (0 : Z × ι → ℝ) j = 0 := rfl
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single k]
  · simp [jog, curry]
  · intro j _ ne
    simp [jog, curry, ne]
  · simp

lemma fit : p.Fits t.stencil := by
  intro n hn x hx
  obtain ⟨⟨k, s⟩, hk, rfl⟩ := Finset.mem_image.mp hn
  let j : Z := ⟨k, (stop_mem _).mp hk⟩
  change gain p beat (j, s) ≤ jog beat 0 (j, s) ⬝ᵥ x
  rw [gain_here, dot]
  match s with
  | none => simp [dial, move]
  | some (some i) =>
    simpa [dial, move, rise, Pi.single_apply] using
      mul_le_mul_of_nonneg_left (show p.v (j, i) ≤ x _ from hx.1 _) (t.beat_pos j).le
  | some none =>
    have := hx.2 j
    rw [Finset.sum_sub_distrib, sub_le_iff_le_add'] at this
    simpa [dial, move, dip, ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (neg_le_neg this) (t.beat_pos j).le

/-- Air clearance for the stencil neighborhood; the extra negative shifts
allow the simultaneous positive move in turn clearance. -/
def air (beat : Z → ℝ) : Air (Z × ι) where
  shifts := (stops Z).image (fun s => (jog beat 0 s, 0)) ∪
    (stops Z).image fun s => (-jog beat 0 s, 0)
  upper := 1
  pos := one_pos

include t in
lemma clear {x : Z × ι → ℝ} {b w z : ℝ} (hz : 0 < z) (k : Z)
    {K : Set (Z × ι → ℝ)} {K₀ : Set (ι → ℝ)}
    (h : (air beat).Clear K x b w)
    (cone : ∀ y ∈ K, Function.curry (z • y) k ∈ K₀) :
    CanRise K₀ (Function.curry (z • x) k) (z*w*beat k) := by
  have move_mem (s : Stroke ι) :
      move s (Function.curry (z • x) k) (z*w*beat k) ∈ K₀ := by
    have mem : (jog beat 0 (k, s), 0) ∈ (air beat).shifts :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(k, s), by simp, rfl⟩)
    have := cone _ (h.clear _ mem).1
    dsimp only at this
    rw [← jog_shift, jog_here] at this
    exact this
  refine ⟨mul_pos (mul_pos hz h.w_pos) (t.beat_pos k), cone _ h.y_mem,
    fun i => move_mem (some (some i)), move_mem (some none), ?_⟩
  have mem : (-jog beat (0 : Z × ι → ℝ) (k, some none), 0) ∈ (air beat).shifts :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, some none), by simp, rfl⟩)
  have := cone _ (h.clear _ mem).1
  dsimp only at this
  rw [smul_neg, ← neg_smul, ← jog_shift, jog_here] at this
  have n (a : ℝ) : -(fun _ : ι => -a) = (fun _ => a) :=
    funext fun _ => neg_neg _
  simpa [move, dip, sub_eq_add_neg, n] using this

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Timing
