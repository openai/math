module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric

/-!
# Truncated distances in metric spaces

`tailNorm x y s` ("tail fee") measures the L² size of the tail of
the move `x → y` beyond threshold (strike) `s`. Concretely, think of
the distance that would have to be paid to bring `y` within an `s`-wide
strip about `x`. Symmetric in our usage here.

Unlike distance, it can distinguish thin tail from broad distribution.
Unlike an actual strip-containment condition, the estimates of interest
are robust to small (distance) errors.
Crucially one can still *talk* about these tails on limit and subspaces
which need not themselves be lattices.

We do **not** require convergence to zero as `s → ∞`. Writing
`VanishingTail x y` if we do have convergence, this provides useful
closed equivalence classes ("tameness").

A key feature on centered metric wire spaces `X` with `MassTail X`:
the *dilution* inequality. `tailNorm_pack_lower_right` and
`tailNorm_pack_lower_left` let us cancel even unrelated auxiliary factors.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel
open scoped unitInterval

open Filter
open scoped Topology

namespace CAT

class Tail (X : Type*) [MetricSpace X] [Space X] where
  /-- Symmetric tail fee at nonnegative strike. Use strike zero for negative inputs. -/
  tailNorm : X → X → ℝ → ℝ
  tailNorm_nonneg (x y : X) (s : ℝ) : 0 ≤ tailNorm x y s
  tailNorm_comm (x y : X) (s : ℝ) : tailNorm x y s = tailNorm y x s
  tailNorm_antitone (x y : X) : Antitone (tailNorm x y)
  tailNorm_of_nonpos (x y : X) {s : ℝ} (hs : s ≤ 0) : tailNorm x y s = dist x y
  tailNorm_lip (x y : X) (s t : ℝ) : |tailNorm x y s - tailNorm x y t| ≤ |s - t|
  tailNorm_triangle (x y z : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tailNorm x z (s + t) ≤ tailNorm x y s + tailNorm y z t
  tailNorm_chord_le (x y z w : X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : I) :
    tailNorm (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
      (1 - (t : ℝ)) * tailNorm x z r + t * tailNorm y w s

export Tail (tailNorm tailNorm_nonneg tailNorm_comm tailNorm_antitone tailNorm_of_nonpos
  tailNorm_lip tailNorm_triangle tailNorm_chord_le)

class WTail (X : Type*) [MetricSpace X] [Space X] [WSpace X] [Tail X] : Prop where
  tailNorm_wCenter_le (x y : C(Circle, X)) (s : ℝ) :
    tailNorm (wCenter x) (wCenter y) s ≤ ∫ z, tailNorm (x z) (y z) s ∂circleMeasure

export WTail (tailNorm_wCenter_le)

variable {X : Type*} [MetricSpace X] [Space X] [Tail X]

/-- The move from `x` to `y` has vanishing tail. -/
def VanishingTail (x y : X) : Prop :=
  Tendsto (tailNorm x y) atTop (𝓝 0)

@[simp] lemma tailNorm_zero (x y : X) : tailNorm x y 0 = dist x y := tailNorm_of_nonpos _ _ le_rfl

lemma tailNorm_max (x y : X) (s : ℝ) : tailNorm x y (max s 0) = tailNorm x y s := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, tailNorm_zero, tailNorm_of_nonpos _ _ h]
  · rw [max_eq_left h]

lemma tailNorm_le_dist (x y : X) (s : ℝ) : tailNorm x y s ≤ dist x y := by
  rw [← tailNorm_max, ← tailNorm_zero]
  exact tailNorm_antitone _ _ (le_max_right _ _)

@[simp] lemma tailNorm_self (x : X) (s : ℝ) : tailNorm x x s = 0 :=
  le_antisymm ((tailNorm_le_dist ..).trans_eq (dist_self _)) (tailNorm_nonneg ..)

lemma dist_le_tailNorm (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    dist x y ≤ tailNorm x y s + s := by
  have h := tailNorm_lip x y s 0
  rw [tailNorm_zero, sub_zero, abs_of_nonneg hs, abs_sub_le_iff] at h
  linarith [h.2]

lemma tailNorm_triangle_right (x y z : X) (s : ℝ) :
    tailNorm x z s ≤ tailNorm x y s + dist y z := by
  simpa only [add_zero, tailNorm_max, tailNorm_zero] using
    tailNorm_triangle x y z (le_max_right s _) (le_refl 0)

lemma tailNorm_triangle_left (x y z : X) (s : ℝ) :
    tailNorm x z s ≤ dist x y + tailNorm y z s := by
  simpa only [zero_add, tailNorm_max, tailNorm_zero] using
    tailNorm_triangle x y z (le_refl 0) (le_max_right s _)

lemma tailNorm_lip_pair (x y z w : X) (s : ℝ) :
    |tailNorm x y s - tailNorm z w s| ≤ dist x z + dist y w := by
  rw [abs_sub_le_iff]
  constructor
  · rw [dist_comm y w]
    linarith [tailNorm_triangle_right x w y s, tailNorm_triangle_left x z w s]
  · rw [dist_comm x z]
    linarith [tailNorm_triangle_right z y w s, tailNorm_triangle_left z x y s]

theorem tendsto_tailNorm
    {α : Type*} {l : Filter α} {x y : α → X} {s : α → ℝ} {z w : X} {t : ℝ}
    (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 w)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => tailNorm (x i) (y i) (s i)) l (𝓝 (tailNorm z w t)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy hs ⊢
  have h := (hx.add hy).add hs
  simp only [add_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (tailNorm z w (s i)) _).trans
    (add_le_add (tailNorm_lip_pair ..) (tailNorm_lip ..))

@[fun_prop] lemma continuous_tailNorm
    {α : Type*} [TopologicalSpace α] {x y : α → X} {s : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hs : Continuous s) :
    Continuous (fun i => tailNorm (x i) (y i) (s i)) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_tailNorm (hx.tendsto _) (hy.tendsto _) (hs.tendsto _)

lemma tFee_chord_le' (x y z w : X) (s : ℝ) (t : I) :
    tailNorm (chord x y t) (chord z w t) s ≤ (1 - (t : ℝ)) * tailNorm x z s + t * tailNorm y w s := by
  have h := tailNorm_chord_le x y z w (le_max_right s _) (le_max_right s _) t
  rw [← add_mul, sub_add_cancel, one_mul, tailNorm_max, tailNorm_max, tailNorm_max] at h
  exact h

/-- Exact scaling along a segment. -/
lemma tailNorm_chord (x y : X) (s : ℝ) (t : I) :
    tailNorm x (chord x y t) ((t : ℝ) * s) = t * tailNorm x y s := by
  rcases le_total s 0 with h | h
  · rw [tailNorm_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos t.2.1 h),
      tailNorm_of_nonpos _ _ h, dist_comm x, dist_chord_left]
  apply le_antisymm
  · simpa using tailNorm_chord_le x x x y (le_refl 0) h t
  · have h₁ := tailNorm_chord_le x y y y h (le_refl 0) t
    have h₂ := tailNorm_triangle x (chord x y t) y (mul_nonneg t.2.1 h)
      (mul_nonneg (sub_nonneg.mpr t.2.2) h)
    rw [chord_same, tailNorm_self, mul_zero, add_zero, add_zero] at h₁
    rw [add_comm ((t : ℝ)*s), ← add_mul, sub_add_cancel, one_mul] at h₂
    linarith only [h₁, h₂]

end CAT

namespace Circuit
open CAT

variable {R : Type*} [GateSystem R] (X : R → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [∀ A, Tail (X A)]

/-- Tail invariance in the monoidal structure. -/
class MassTail : Prop where
  tailNorm_run {A B} (g : A ⇝ B) (x y : X A) (s : ℝ) : tailNorm (run g x) (run g y) s = tailNorm x y s
  tailNorm_pack_right {A B} (x y : X A) (z : X B) (s : ℝ) :
    tailNorm (x ⊠ z) (y ⊠ z) s = tailNorm x y s

export MassTail (tailNorm_run tailNorm_pack_right)
attribute [simp] tailNorm_run tailNorm_pack_right

variable {X} [MassTail X] {A B : R}

@[simp] lemma tailNorm_pack_left (x : X A) (y z : X B) (s : ℝ) :
    tailNorm (x ⊠ y) (x ⊠ z) s = tailNorm y z s := by
  rw [← tailNorm_run swapG, run_swap, run_swap, tailNorm_pack_right]

lemma tailNorm_pack_le (x y : X A) (z w : X B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tailNorm (x ⊠ z) (y ⊠ w) (s + t) ≤ tailNorm x y s + tailNorm z w t := by
  simpa using tailNorm_triangle (x ⊠ z) (y ⊠ z) (y ⊠ w) hs ht

variable [IsometricGates X] [Nice X]

/-- Squaring the space for an auxiliary move gains a factor in the
length, without increasing the combined tail. -/
private lemma halve (x y : X A) (z w : X B) (s : ℝ) :
    ∃ (b : R) (z' w' : X b),
      dist z' w' ≤ (3/4) * dist z w ∧
      tailNorm (x ⊠ z') (y ⊠ w') s ≤ tailNorm (x ⊠ z) (y ⊠ w) s := by
  refine ⟨_, z ⊠ z, chord (w ⊠ z) (z ⊠ w) halfTime, ?_, ?_⟩
  · have h := cn (w ⊠ z) (z ⊠ w) halfTime (z ⊠ z)
    rw [dist_pack_right, dist_pack_left, sq_pack, coe_halfTime, dist_comm w z] at h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    nlinarith only [sq_nonneg (dist z w)]
  · have hz : tailNorm (x ⊠ z ⊠ z) (y ⊠ w ⊠ z) s = tailNorm (x ⊠ z) (y ⊠ w) s := by
      rw [← tailNorm_run (invG assocG), run_inv_assoc, run_inv_assoc, tailNorm_pack_right]
    have hw : tailNorm (x ⊠ z ⊠ z) (y ⊠ z ⊠ w) s = tailNorm (x ⊠ z) (y ⊠ w) s := by
      rw [← tailNorm_run (idG ⨷ swapG)]
      simp only [run_par, run_swap, run_id, hz]
    have h := tFee_chord_le' (x ⊠ z ⊠ z) (x ⊠ z ⊠ z) (y ⊠ w ⊠ z) (y ⊠ z ⊠ w) s halfTime
    rw [chord_same, hz, hw, ← add_mul, sub_add_cancel, one_mul] at h
    rw [(isometry_pack_left y).map_chord]
    exact h

/-- Dilution inequality, on dropping right-hand factor. -/
lemma tailNorm_pack_lower_right (x y : X A) (z w : X B) (s : ℝ) :
    tailNorm x y s ≤ tailNorm (x ⊠ z) (y ⊠ w) s := by
  have hb (n : ℕ) : tailNorm x y s ≤ tailNorm (x ⊠ z) (y ⊠ w) s + (3/4)^n * dist z w := by
    induction n generalizing B with
    | zero =>
      simpa [dist_comm w z] using
        tailNorm_triangle_right (x ⊠ z) (y ⊠ w) (y ⊠ z) s
    | succ n ih =>
      obtain ⟨b,z',w',hd,hf⟩ := halve x y z w s
      apply (ih z' w').trans
      rw [pow_succ, mul_assoc]
      exact add_le_add hf (mul_le_mul_of_nonneg_left hd (by positivity))
  have ht : Tendsto (fun n : ℕ => (3/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto' (tendsto_const_nhds.add (ht.mul_const (dist z w))) hb

/-- Dilution inequality, on dropping left-hand factor. -/
lemma tailNorm_pack_lower_left (x y : X A) (z w : X B) (s : ℝ) :
    tailNorm z w s ≤ tailNorm (x ⊠ z) (y ⊠ w) s := by
  rw [← tailNorm_run swapG (x ⊠ z), run_swap, run_swap]
  exact tailNorm_pack_lower_right ..

end Circuit

namespace CAT

variable {X : Type*} [MetricSpace X] [Space X] [Tail X] {x y z w : X}

@[simp, refl] lemma VanishingTail.refl (x : X) : VanishingTail x x := by
  change Tendsto (fun s => tailNorm x x s) _ _
  simp

@[symm] lemma VanishingTail.symm (h : VanishingTail x y) : VanishingTail y x := by
  unfold VanishingTail
  rw [show tailNorm y x = tailNorm x y from funext (tailNorm_comm _ _)]
  exact h

lemma VanishingTail.exists_lt (h : VanishingTail x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ tailNorm x y s < ε :=
  ((eventually_gt_atTop (0 : ℝ)).and
    ((show Tendsto _ _ _ from h).eventually (gt_mem_nhds hε))).exists

lemma liquid_of_exists (h : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, tailNorm x y s ≤ ε) : VanishingTail x y := by
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall (fun s => ha.trans_le (tailNorm_nonneg ..))
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨s,hs⟩ := h b hb
    exact (eventually_ge_atTop s).mono fun _ ht => (tailNorm_antitone x y ht).trans_lt (hs.trans_lt hba)

@[trans] lemma VanishingTail.trans (hxy : VanishingTail x y) (hyz : VanishingTail y z) : VanishingTail x z := by
  apply liquid_of_exists
  intro ε hε
  obtain ⟨s,hs,h₁⟩ := hxy.exists_lt (half_pos hε)
  obtain ⟨t,ht,h₂⟩ := hyz.exists_lt (half_pos hε)
  exact ⟨_, (tailNorm_triangle x y z hs.le ht.le).trans (by linarith)⟩

lemma VanishingTail.chord (hx : VanishingTail x z) (hy : VanishingTail y w) (t : I) :
    VanishingTail (chord x y t) (chord z w t) := by
  unfold VanishingTail at *
  refine squeeze_zero (fun _ => tailNorm_nonneg ..) (fun _ => tFee_chord_le' ..) ?_
  simpa using (hx.const_mul (1 - (t : ℝ))).add (hy.const_mul (t : ℝ))

lemma isClosed_liquid : IsClosed {p : X × X | VanishingTail p.1 p.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x,y⟩ h
  change VanishingTail x y
  apply liquid_of_exists
  intro ε hε
  obtain ⟨⟨z,w⟩, hl, hd⟩ := Metric.mem_closure_iff.mp h (ε/3) (by positivity)
  change VanishingTail z w at hl
  change max (dist x z) (dist y w) < _ at hd
  rw [max_lt_iff] at hd
  obtain ⟨s,-,hs⟩ := hl.exists_lt (show 0 < ε/3 by positivity)
  refine ⟨s, ?_⟩
  linarith [(abs_le.mp (tailNorm_lip_pair x y z w s)).2]

lemma isClosed_liquid_left (x : X) : IsClosed {y | VanishingTail x y} :=
  isClosed_liquid.preimage (continuous_const.prodMk continuous_id)

open MeasureTheory in
lemma VanishingTail.wCenter [WSpace X] [WTail X] (f g : C(Circle, X))
    (h : ∀ z, VanishingTail (f z) (g z)) : VanishingTail (wCenter f) (wCenter g) := by
  refine squeeze_zero (fun _ => tailNorm_nonneg ..) (fun s => tailNorm_wCenter_le f g s) ?_
  rw [← (show (∫ _z : Circle, (0:ℝ) ∂circleMeasure) = 0 by simp)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => dist (f z) (g z)) ?_ ?_
    (loop_integrable (f.continuous.dist g.continuous)) (Eventually.of_forall h)
  · exact Eventually.of_forall (fun s =>
      (continuous_tailNorm f.continuous g.continuous continuous_const).aestronglyMeasurable)
  · refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    rw [Real.norm_of_nonneg (tailNorm_nonneg ..)]
    exact tailNorm_le_dist ..

open Circuit

variable {R : Type*} [GateSystem R] {V : R → Type*} [Wires V]
    [∀ A, MetricSpace (V A)] [∀ A, Space (V A)] [∀ A, Tail (V A)] [MassTail V]
    {A B : R}

@[simp] lemma liquid_run_iff (g : A ⇝ B) (x y : V A) : VanishingTail (run g x) (run g y) ↔ VanishingTail x y :=
  by unfold VanishingTail; rw [show tailNorm (run g x) (run g y) = tailNorm x y from funext (tailNorm_run _ _ _)]

lemma VanishingTail.run (g : A ⇝ B) {x y : V A} (h : VanishingTail x y) : VanishingTail (run g x) (run g y) :=
  (liquid_run_iff ..).mpr h

lemma VanishingTail.pack {x y : V A} {z w : V B} (h : VanishingTail x y) (h' : VanishingTail z w) :
    VanishingTail (x ⊠ z) (y ⊠ w) := by
  apply VanishingTail.trans (y := y ⊠ z)
  · change Tendsto (fun s => tailNorm (x ⊠ z) (y ⊠ z) s) _ _
    simp only [tailNorm_pack_right]
    exact h
  · change Tendsto (fun s => tailNorm (y ⊠ z) (y ⊠ w) s) _ _
    simp only [tailNorm_pack_left]
    exact h'

@[simp] lemma liquid_pack_iff [IsometricGates V] [Nice V] (x y : V A) (z w : V B) :
    VanishingTail (x ⊠ z) (y ⊠ w) ↔ VanishingTail x y ∧ VanishingTail z w := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.pack h.2⟩
  · exact squeeze_zero (fun s => tailNorm_nonneg x y s) (tailNorm_pack_lower_right x y z w) h
  · exact squeeze_zero (fun s => tailNorm_nonneg z w s) (tailNorm_pack_lower_left x y z w) h

end CAT

end OAI.NumberTheory.Transcendence.Schanuel
