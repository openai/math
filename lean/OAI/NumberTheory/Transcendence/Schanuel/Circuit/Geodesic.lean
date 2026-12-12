module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays

/-!
# Tensor-compatible geodesics
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

variable {R : Type*} [GateSystem R] {S : R → Type*} [∀ a, MetricSpace (S a)] [Wires S] {a b : R}

theorem Circuit.run_chord [IsometricGates S] [Space (S a)] [Space (S b)]
    (g : a ⇝ b) (x y : S a) (t : I) :
    run g (chord x y t) = chord (run g x) (run g y) t :=
  (isometry_run g).map_chord x y t

variable [Nice S]

theorem Circuit.chord_pack [Space (S a)] [Space (S b)] [Space (S (a ◇ b))]
    (x y : S a) (u v : S b) (t : I) :
    chord (x ⊠ u) (y ⊠ v) t = chord x y t ⊠ chord u v t := by
  symm
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.2.1 dist_nonneg)
    rw [sq_pack, dist_chord_left, dist_chord_left, mul_pow, mul_pow, mul_pow, sq_pack, ← mul_add]
  · refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [sq_pack, dist_chord_right, dist_chord_right, mul_pow, mul_pow, mul_pow, sq_pack, ← mul_add]

namespace CAT.Ray

variable (r : Ray (S a)) (s : Ray (S b))

/-- Product ray. -/
def pack (r : Ray (S a)) (s : Ray (S b)) : Ray (S (a ◇ b)) where
  path t := r t ⊠ s t
  speed := √(r.speed ^ 2 + s.speed ^ 2)
  dist_eq p q := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [sq_pack, r.dist_eq, s.dist_eq, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), mul_add]

@[simp] theorem pack_apply (t : ℝ≥0) : (r.pack s) t = r t ⊠ s t := rfl

@[simp] theorem pack_speed_sq : (r.pack s).speed ^ 2 = r.speed ^ 2 + s.speed ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem bus_pack (x : S a) (y : S b) :
    (r.pack s).bus (x ⊠ y) = r.bus x + s.bus y := by
  refine tendsto_nhds_unique ((r.pack s).tendsto_sq _) ?_
  refine ((r.tendsto_sq x).add (s.tendsto_sq y)).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [pack_apply, sq_pack, mul_pow, mul_pow, mul_pow, pack_speed_sq]
  ring

theorem flow_pack [∀ a, Space (S a)] [∀ a, CompleteSpace (S a)]
    (t : ℝ≥0) (x : S a) (y : S b) :
    (r.pack s).flow t (x ⊠ y) = r.flow t x ⊠ s.flow t y := by
  symm
  apply eq_flow
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.2 (r.pack s).speed_nonneg)
    rw [sq_pack, dist_flow, dist_flow, mul_pow, mul_pow, mul_pow, pack_speed_sq, ← mul_add]
  · rw [bus_pack, bus_pack, bus_flow, bus_flow, pack_speed_sq]
    exact le_of_eq (by ring)

end CAT.Ray

namespace CAT.Line

variable (r : Line (S a)) (s : Line (S b))

/-- Product line. -/
def pack (r : Line (S a)) (s : Line (S b)) : Line (S (a ◇ b)) where
  path t := r t ⊠ s t
  speed := √(r.speed ^ 2 + s.speed ^ 2)
  dist_eq p q := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [sq_pack, r.dist_eq, s.dist_eq, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), mul_add]

@[simp] theorem pack_apply (t : ℝ) : (r.pack s) t = r t ⊠ s t := rfl

@[simp] theorem pack_speed_sq : (r.pack s).speed ^ 2 = r.speed ^ 2 + s.speed ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem pack_pos : (r.pack s).pos = r.pos.pack s.pos := rfl
@[simp] theorem pack_neg : (r.pack s).neg = r.neg.pack s.neg := rfl

theorem mem_parallel_pack (x : S a) (y : S b) :
    x ⊠ y ∈ (r.pack s).parallel ↔ x ∈ r.parallel ∧ y ∈ s.parallel := by
  simp only [parallel, Set.mem_ofPred_eq, pack_pos, pack_neg, Ray.bus_pack]
  rw [add_add_add_comm, add_eq_zero_iff_of_nonneg (r.bus_add_nonneg x) (s.bus_add_nonneg y)]

theorem shift_pack [∀ a, Space (S a)] [∀ a, CompleteSpace (S a)]
    (t : ℝ) (x : S a) (y : S b) :
    (r.pack s).shift t (x ⊠ y) = r.shift t x ⊠ s.shift t y := by
  rcases signs t with ⟨u, rfl⟩|⟨u,rfl⟩
  · rw [shift_pos, shift_pos, shift_pos, pack_pos, Ray.flow_pack]
  · rw [shift_neg, shift_neg, shift_neg, pack_neg, Ray.flow_pack]

end CAT.Line

end OAI.NumberTheory.Transcendence.Schanuel
