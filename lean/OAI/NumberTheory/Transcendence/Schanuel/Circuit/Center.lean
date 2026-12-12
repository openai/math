module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT Filter
open scoped unitInterval Topology

variable {R : Type*} [GateSystem R]
variable {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
variable {A B C : R}

def Balanced (x y : X A) : Prop :=
  dist (x ⊠ x) (y ⊠ y) ^ 2 = 2 * dist x y ^ 2

def pairing (x y : X A) (z w : X B) : ℝ :=
  (dist (x ⊠ z) (y ⊠ w) ^ 2 - dist x y ^ 2 - dist z w ^ 2) / 2

theorem sq_pack_eq (x y : X A) (z w : X B) :
    dist (x ⊠ z) (y ⊠ w) ^ 2 =
      dist x y ^ 2 + dist z w ^ 2 + 2 * pairing x y z w := by
  unfold pairing; ring

theorem balanced_iff (x y : X A) : Balanced x y ↔ pairing x y x y = 0 := by
  rw [Balanced, sq_pack_eq]
  constructor <;> intro h <;> linarith

@[refl, simp] theorem Balanced.refl (x : X A) : Balanced x x := by
  simp [Balanced]

@[symm] theorem Balanced.symm {x y : X A} (h : Balanced x y) : Balanced y x := by
  rw [Balanced, dist_comm, dist_comm y x]
  exact h

variable [IsometricGates X]

theorem pairing_symm (x y : X A) (z w : X B) :
    pairing x y z w = pairing z w x y := by
  rw [pairing, pairing, ← dist_run swapG, run_swap, run_swap, sub_right_comm]

theorem pairing_le (x y : X A) (z w : X B) :
    pairing x y z w ≤ dist x y * dist z w := by
  unfold pairing
  linear_combination
    (pow_le_pow_left₀ dist_nonneg (dist_pack_le x y z w) 2) / 2

theorem Balanced.run {x y : X A} (h : Balanced x y) (g : A ⇝ B) :
    Balanced (run g x) (run g y) := by
  rw [Balanced, ← run_par, ← run_par, dist_run, dist_run]
  exact h

theorem isClosed_balanced (A : R) :
    IsClosed { p : X A × X A | Balanced p.1 p.2 } := by
  unfold Balanced
  apply isClosed_eq
  · have h : Continuous (fun x : X A => x ⊠ x) :=
      continuous_pack.comp (continuous_id.prodMk continuous_id)
    exact ((h.comp continuous_fst).dist (h.comp continuous_snd)).pow 2
  · fun_prop

section Geometry

variable [∀ A, Space (X A)]

theorem pack_chord_right (x y : X A) (t : I) (z : X B) :
    chord x y t ⊠ z = chord (x ⊠ z) (y ⊠ z) t :=
  (isometry_pack_right z).map_chord x y t

theorem pack_chord_left (x : X A) (z w : X B) (t : I) :
    x ⊠ chord z w t = chord (x ⊠ z) (x ⊠ w) t :=
  (isometry_pack_left x).map_chord z w t

private theorem joint_le (x y : X A) (z w : X B) (t : I) :
    dist (chord x y t ⊠ chord z w t) (x ⊠ z) ≤ t * dist (x ⊠ z) (y ⊠ w) := by
  rw [dist_comm, pack_chord_right]
  have ht := unitInterval.nonneg t
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_pack_left, dist_pack_right, dist_comm z, dist_chord_left, pack_chord_left]
  have h := cn (y ⊠ z) (y ⊠ w) t (x ⊠ z)
  rw [dist_pack_right, dist_pack_left] at h
  linear_combination (t : ℝ) * h

theorem chord_pack' (x y : X A) (z w : X B) (t : I) :
    chord (x ⊠ z) (y ⊠ w) t = chord x y t ⊠ chord z w t := by
  symm
  refine eq_chord (joint_le ..) ?_
  rw [dist_comm (x ⊠ z)]
  simpa only [chord_symm, unitInterval.coe_symm_eq] using joint_le y x w z (σ t)

theorem parallelogram (x y : X A) (z w : X B) :
    dist (x ⊠ z) (y ⊠ w) ^ 2 + dist (x ⊠ w) (y ⊠ z) ^ 2 =
      2 * (dist x y ^ 2 + dist z w ^ 2) := by
  refine le_antisymm ?_ ?_
  · have h := (sq_nonneg _).trans
      (cn_joint (x ⊠ z) (x ⊠ w) (y ⊠ w) (y ⊠ z) halfTime)
    simp only [coe_halfTime, cross, dist_pack_right, dist_pack_left,
      dist_comm w z] at h
    linear_combination 4 * h
  · have h := cn_joint (x ⊠ z) (x ⊠ w) (y ⊠ z) (y ⊠ w) halfTime
    rw [← pack_chord_right, ← pack_chord_right] at h
    simp only [coe_halfTime, cross, dist_pack_right, dist_pack_left] at h
    linear_combination 4 * h

theorem pairing_neg (x y : X A) (z w : X B) :
    pairing x y w z = -pairing x y z w := by
  rw [pairing, pairing, dist_comm w z]
  linear_combination (parallelogram x y z w) / 2

theorem abs_pairing_le (x y : X A) (z w : X B) :
    |pairing x y z w| ≤ dist x y * dist z w := by
  refine abs_le.mpr ⟨neg_le.mp ?_, pairing_le ..⟩
  rw [← pairing_neg, dist_comm z w]
  exact pairing_le ..

omit [∀ A, Space (X A)] in
private theorem dist_acb (x y : X A) (z w : X B) (u v : X C) :
    dist ((x ⊠ u) ⊠ z) ((y ⊠ v) ⊠ w) =
    dist ((x ⊠ z) ⊠ u) ((y ⊠ w) ⊠ v) := by
  rw [← dist_run (assocG ⨟ idG ⨷ swapG ⨟ invG assocG)]
  simp [run_seq]

/-- Box identity: algebraic elimination using three ways of applying the
parallelogram law to triples. -/
theorem pairing_pack (x y : X A) (z w : X B) (u v : X C) :
    pairing (x ⊠ z) (y ⊠ w) u v = pairing x y u v + pairing z w u v := by
  have h₂ := parallelogram (x ⊠ u) (y ⊠ v) z w
  rw [dist_acb x y z w u v, dist_acb x y w z u v] at h₂
  have re (z w : X B) (u v : X C) :
      dist (x ⊠ z ⊠ u) (y ⊠ w ⊠ v) = dist ((x ⊠ z) ⊠ u) ((y ⊠ w) ⊠ v) := by
    rw [← dist_run (invG assocG), run_inv_assoc, run_inv_assoc]
  have h₃ := parallelogram x y (z ⊠ v) (w ⊠ u)
  rw [re, re] at h₃
  unfold pairing
  linear_combination
    (parallelogram (x ⊠ z) (y ⊠ w) u v + h₂ - h₃) / 4 -
      (parallelogram z w u v) / 2

theorem pairing_pack' (x y : X A) (z w : X B) (u v : X C) :
    pairing x y (z ⊠ u) (w ⊠ v) = pairing x y z w + pairing x y u v := by
  rw [pairing_symm, pairing_pack, pairing_symm z w, pairing_symm u v]

theorem pairing_double (x y : X A) :
    pairing (x ⊠ x) (y ⊠ y) (x ⊠ x) (y ⊠ y) = 4 * pairing x y x y := by
  rw [pairing_pack, pairing_pack']; ring

end Geometry

/-! ## Amplification -/

@[implicit_reducible] def ampR (A : R) : ℕ → R
  | 0 => A
  | n+1 => ampR A n ◇ ampR A n

def amp (x : X A) : (n : ℕ) → X (ampR A n)
  | 0 => x
  | n+1 => amp x n ⊠ amp x n

variable [∀ A, Space (X A)]

theorem pairing_amp (x y : X A) (z w : X B) (n : ℕ) :
    pairing (amp x n) (amp y n) z w = 2 ^ n * pairing x y z w := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih => rw [pow_succ, amp, amp, pairing_pack, ih]; ring

theorem sq_amp (x y : X A) (n : ℕ) :
    dist (amp x n) (amp y n) ^ 2 =
      2 ^ n * (dist x y ^ 2 + (2 ^ n - 1) * pairing x y x y) := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, zero_mul, add_zero, one_mul]
    rfl
  | succ n ih =>
    rw [pow_succ _ n, amp, amp, sq_pack_eq, pairing_amp, pairing_symm, pairing_amp, ih]
    ring

theorem tendsto_sq_amp (x y : X A) :
    Tendsto (fun n => (dist (amp x n) (amp y n) / 2 ^ n) ^ 2)
      atTop (𝓝 (pairing x y x y)) := by
  have h := tendsto_const_nhds (x := pairing x y x y) |>.add
    (tendsto_const_nhds (x := dist x y ^ 2 - pairing x y x y) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)))
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [div_pow, sq_amp]
  field_simp
  ring

theorem pairing_nonneg (x y : X A) : 0 ≤ pairing x y x y :=
  ge_of_tendsto' (tendsto_sq_amp ..) fun _ => sq_nonneg _

theorem Balanced.of_sq_le {x y : X A}
    (h : dist (x ⊠ x) (y ⊠ y) ^ 2 ≤ 2 * dist x y ^ 2) : Balanced x y := by
  rw [balanced_iff]
  rw [sq_pack_eq] at h
  linarith [pairing_nonneg x y]

theorem Balanced.dist_amp {x y : X A} (h : Balanced x y) (n : ℕ) :
    dist (amp x n) (amp y n) = (√2)^n * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [sq_amp, (balanced_iff ..).mp h, mul_zero, add_zero, mul_pow,
    pow_right_comm (√2) n, Real.sq_sqrt (by norm_num)]

theorem Balanced.tendsto {x y : X A} (h : Balanced x y) :
    Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 0) := by
  have hs := tendsto_sq_amp x y
  rw [(balanced_iff ..).mp h] at hs
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  exact ht.congr (fun n => Real.sqrt_sq (by positivity))

theorem Balanced.of_tendsto {x y : X A}
    (h : Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 0)) :
    Balanced x y := by
  rw [balanced_iff]
  exact tendsto_nhds_unique (tendsto_sq_amp ..) (by simpa using h.pow 2)

theorem Balanced.of_bound {x y : X A} (M : ℝ)
    (h : ∀ n, dist (amp x n) (amp y n) ≤ (√2)^n * M) :
    Balanced x y := by
  apply Balanced.of_tendsto
  have hc : √2 / 2 < 1 := by
    rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hc).mul_const M
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => by positivity) ?_ ht
  intro n
  rw [div_pow, div_mul_eq_mul_div]
  gcongr
  exact h n

/-! ## Calculus -/

theorem Balanced.pairing_zero {x y : X A} (h : Balanced x y) (z w : X B) :
    pairing x y z w = 0 := by
  have ht := h.tendsto.mul_const (dist z w)
  rw [zero_mul] at ht
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto' ht
  intro n
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  nth_rw 1 [← abs_of_pos (show 0 < (2:ℝ)^n by positivity)]
  rw [← abs_mul, ← pairing_amp]
  exact abs_pairing_le ..

theorem Balanced.sq_pack_left {x y : X A} (h : Balanced x y) (z w : X B) :
    dist (x ⊠ z) (y ⊠ w) ^ 2 = dist x y ^ 2 + dist z w ^ 2 := by
  rw [sq_pack_eq, h.pairing_zero, mul_zero, add_zero]

theorem Balanced.sq_pack_right (x y : X A) {z w : X B} (h : Balanced z w) :
    dist (x ⊠ z) (y ⊠ w) ^ 2 = dist x y ^ 2 + dist z w ^ 2 := by
  rw [sq_pack_eq, pairing_symm, h.pairing_zero, mul_zero, add_zero]

theorem Balanced.trans {x y z : X A} (h : Balanced x y) (h' : Balanced y z) :
    Balanced x z := by
  apply Balanced.of_bound (dist x y + dist y z)
  intro n
  rw [mul_add, ← h.dist_amp, ← h'.dist_amp]
  exact dist_triangle ..

theorem Balanced.pack {x y : X A} {z w : X B} (h : Balanced x y) (h' : Balanced z w) :
    Balanced (x ⊠ z) (y ⊠ w) := by
  rw [balanced_iff, pairing_pack, h.pairing_zero, h'.pairing_zero, add_zero]

theorem amp_chord (x y : X A) (t : I) (n : ℕ) :
    amp (chord x y t) n = chord (amp x n) (amp y n) t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [amp, amp, amp, chord_pack', ih]

theorem Balanced.chord {x y z w : X A} (h : Balanced x y) (h' : Balanced z w) (t : I) :
    Balanced (chord x z t) (chord y w t) := by
  apply Balanced.of_bound ((1 - (t : ℝ)) * dist x y + t * dist z w)
  intro n
  rw [amp_chord, amp_chord]
  refine (dist_chord_le ..).trans_eq ?_
  rw [h.dist_amp, h'.dist_amp]
  ring

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-! ## The core of a pointed rig -/

open CAT
open scoped unitInterval

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)]

/-- Specified origins, compatible with tensor and preserved up to balance. -/
class Anchor where
  basePt (A) : X A
  base_unit : basePt unitR = vac
  base_pair (A B) : basePt (A ◇ B) = basePt A ⊠ basePt B
  run_balanced {A B} (g : A ⇝ B) : Balanced (basePt B) (run g (basePt A))

export Anchor (basePt)

variable [Anchor X]

@[ext]
structure CoreState (A : R) where
  val : X A
  balanced : Balanced (basePt A) val

namespace CoreState

variable {X} {A B : R}

instance : CoeOut (CoreState X A) (X A) := ⟨val⟩

@[simp] theorem val_mk (x : X A) (h) :
    (⟨x,h⟩ : CoreState X A).val = x := rfl

theorem val_injective : Function.Injective (val : CoreState X A → X A) :=
  fun _ _ => CoreState.ext

instance : MetricSpace (CoreState X A) := .induced val val_injective inferInstance

@[simp] theorem dist_val (x y : CoreState X A) :
    dist x.val y.val = dist x y := rfl

theorem isometry_val : Isometry (val : CoreState X A → X A) :=
  Isometry.of_dist_eq dist_val

@[fun_prop] theorem continuous_val : Continuous (val : CoreState X A → X A) :=
  isometry_val.continuous

theorem mem_range {x : X A} :
    x ∈ Set.range val ↔ Balanced (basePt A) x :=
  ⟨by rintro ⟨x,rfl⟩; exact x.balanced, fun h => ⟨⟨x,h⟩,rfl⟩⟩

def origin (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)] [Anchor X]
    (A : R) : CoreState X A :=
  ⟨basePt A, .refl _⟩

@[simp] theorem val_origin : (origin X A).val = basePt A := rfl

instance : Nonempty (CoreState X A) := ⟨origin X A⟩

variable [IsometricGates X]

theorem isClosed_range : IsClosed (Set.range (val : CoreState X A → X A)) := by
  have hs : Set.range val = {x : X A | Balanced (basePt A) x} := Set.ext fun _ => mem_range
  rw [hs]
  exact (isClosed_balanced (X := X) A).preimage
    ((continuous_const (y := basePt A)).prodMk continuous_id)

instance [CompleteSpace (X A)] : CompleteSpace (CoreState X A) :=
  (completeSpace_iff_isComplete_range isometry_val.isUniformInducing).mpr
    isClosed_range.isComplete

variable [∀ A, Space (X A)]

theorem geoconvex_range : Geoconvex (Set.range (val : CoreState X A → X A)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t
  apply mem_range.mpr
  simpa only [chord_same] using x.balanced.chord y.balanced t

instance : Space (CoreState X A) :=
  geoconvex_range.of_range isometry_val

@[simp] theorem val_chord (x y : CoreState X A) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  isometry_val.map_chord x y t

instance : Wires (CoreState X) where
  run g x := ⟨run g x.val, (Anchor.run_balanced g).trans (x.balanced.run g)⟩
  pack x y := ⟨x.val ⊠ y.val, by rw [Anchor.base_pair]; exact x.balanced.pack y.balanced⟩
  vac := ⟨vac, by rw [Anchor.base_unit]⟩
  run_id _ := val_injective (run_id _)
  run_inv g _ := val_injective (run_inv g _)
  run_inv' g _ := val_injective (run_inv' g _)
  run_seq g h _ := val_injective (run_seq g h _)
  run_par g h _ _ := val_injective (run_par g h _ _)
  run_swap _ _ := val_injective (run_swap _ _)
  run_assoc _ _ _ := val_injective (run_assoc _ _ _)
  run_left _ := val_injective (run_left _)
  run_right _ := val_injective (run_right _)

@[simp] theorem val_run (g : A ⇝ B) (x : CoreState X A) :
    (run g x).val = run g x.val := rfl

@[simp] theorem val_pack (x : CoreState X A) (y : CoreState X B) :
    (x ⊠ y).val = x.val ⊠ y.val := rfl

@[simp] theorem val_vac : (vac (X := CoreState X)).val = vac := rfl

theorem balanced_val (x y : CoreState X A) : Balanced x.val y.val :=
  x.balanced.symm.trans y.balanced

instance : IsometricGates (CoreState X) where
  dist_run g x y := dist_run g x.val y.val
  dist_pack_right x y z := dist_pack_right x.val y.val z.val

instance : Nice (CoreState X) where
  sq_pack x y x' y' := (balanced_val x y).sq_pack_left x'.val y'.val

theorem origin_unit : origin X unitR = vac :=
  val_injective Anchor.base_unit

theorem origin_pair (A B : R) : origin X (A ◇ B) = origin X A ⊠ origin X B :=
  val_injective (Anchor.base_pair A B)

end CoreState

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
