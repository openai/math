module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.RegisterCrossing
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
import all OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Crossing

-- For the CAT strip lemma in the earlier crossing proof.

/-!
# Abstract crossing

We adapt the earlier proof of top-temperature crossing (see
its module docstring for discussion). We want more abstract registers
and gates than there, and both top and bottom crossings. Setting up an
appropriate symmetry, bottom crossing follows by reversing temperature axis.

For the cyclic crossing the gate `f` expresses the LatinSquare square,
passing from coordinates `XP` to `XY` (or swapping the names
`X,Y` in the bottom-temperature case). There are companion gates
`g,h` expressing other moves; the triangle equation below says
that both routes from `XP` to `YP` give the same result.
All three are controlled by the first input (preserve first coordinate).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Crossing

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT

variable {R : Type*} [GateSystem R] {X : R} {W : R → Type*} [Wires W]
  (tile : ℝ → ℝ → W X) (f : X ◇ X ⇝ X ◇ X)

@[expose] def Controlled : Prop :=
  ∀ {a b c d : ℝ}, a ≤ b → b ≤ c → c ≤ d →
    run f (tile a d ⊠ tile b c) = tile a d ⊠ tile b c

variable [∀ A, MetricSpace (W A)]

structure Route (q : ℝ) : Prop where
  sq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    dist (tile a b) (tile c d) ^ 2 = ((a-c)^2 + (b-d)^2) * q
  control : Controlled tile f
  triangle : ∃ g h, Controlled tile g ∧ Controlled tile h ∧
    f ⨟ (swapG ⨟ h) = (swapG ⨟ g) ⨟ swapG

namespace Route

variable {tile f} {q : ℝ} (B : Route tile f q)
include B

theorem nonneg : 0 ≤ q := by
  simpa only [sub_self, zero_sub, neg_sq, one_pow, add_zero,
    show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, one_mul]
    using (sq_nonneg _).trans_eq (B.sq (le_refl 0) (show (0 : ℝ) ≤ 1 by norm_num))

private lemma vertical {a s t : ℝ} (ha : a ≤ s) (hst : s ≤ t) :
    dist (tile a s) (tile a t) = (t - s) * √q := by
  apply (sq_eq_sq₀ dist_nonneg
    (mul_nonneg (sub_nonneg.mpr hst) (Real.sqrt_nonneg _))).mp
  rw [B.sq ha (ha.trans hst), mul_pow, Real.sq_sqrt B.nonneg]
  ring

theorem rev : Route (fun a b => tile (-b) (-a)) f q where
  sq hab hcd := by
    rw [B.sq (neg_le_neg hab) (neg_le_neg hcd)]
    ring
  control hab hbc hcd := B.control (neg_le_neg hcd) (neg_le_neg hbc) (neg_le_neg hab)
  triangle := by
    obtain ⟨g,h,p,q,e⟩ := B.triangle
    exact ⟨g,h,fun a b c => p (neg_le_neg c) (neg_le_neg b) (neg_le_neg a),
      fun a b c => q (neg_le_neg c) (neg_le_neg b) (neg_le_neg a),e⟩

variable [IsometricGates W]

private lemma common {a c s t : ℝ} (ha : a ≤ s) (hs : s ≤ c) (ht : c ≤ t) :
    dist (tile a s ⊠ tile a c)
      (run f (tile a c ⊠ tile a t)) = dist (tile a s) (tile a t) := by
  obtain ⟨g,h,p,r,e⟩ := B.triangle
  rw [← dist_run (swapG ⨟ h), ← run_seq, e,
    run_seq, run_seq _ swapG, run_seq, run_swap, run_swap,
    r le_rfl ha hs, p le_rfl (ha.trans hs) ht, run_swap, dist_pack_left]

variable [Nice W] [Space (W (X ◇ X))]

theorem cross
    {a b c s t : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ≤ s) (hs : s ≤ c) (ht : c ≤ t) :
    dist (tile a s ⊠ tile b c)
      (run f (tile a c ⊠ tile b t)) ^ 2 =
        (t-s)^2 * q := by
  have hac := ha.trans hs
  have hat := hac.trans ht
  have hbt := hbc.trans ht
  rw [← Real.sq_sqrt B.nonneg, ← mul_pow,
    show t-s = c-s + (t-c) from by ring, add_mul]
  congr 1
  refine OAI.NumberTheory.Transcendence.Schanuel.Broadcast.strip (tile a c ⊠ tile a c) (tile a s ⊠ tile a c)
    (run f (tile a c ⊠ tile a t)) (tile a c ⊠ tile b c)
    _ _ _ _ ((b-a)^2 * q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dist_pack_right, dist_comm, B.vertical ha hs]
  · rw [dist_pack_right, dist_comm, B.vertical ha hs]
  · rw [dist_pack_left, B.sq hbc hac]
    ring
  · rw [sq_pack, B.vertical ha hs, B.sq hbc hac]
    ring
  · rw [← B.control le_rfl hac le_rfl, dist_run,
      dist_pack_left, B.vertical hac ht]
  · rw [← B.control hab hbc le_rfl, dist_run,
      dist_pack_left, B.vertical hbc ht]
  · rw [dist_run, dist_pack_left, B.sq hbt hat]
    ring
  · rw [← B.control le_rfl hac le_rfl, dist_run,
      dist_pack_left, B.sq hbt hac]
    rw [mul_pow (t-c), Real.sq_sqrt B.nonneg]
    ring
  · rw [B.common ha hs ht, B.vertical ha (hs.trans ht)]
    ring

theorem stroke_high {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Stroke (high tile f a b c) q := by
  intro s t x y hx hy
  rcases hx with ⟨has, hs, rfl⟩ | ⟨hs, rfl⟩ <;>
    rcases hy with ⟨hat, ht, rfl⟩ | ⟨ht, rfl⟩
  · rw [dist_pack_right, B.sq has hat]
    ring
  · rw [B.cross hab hbc has hs ht]
    ring
  · rw [dist_comm, B.cross hab hbc hat ht hs]
  · rw [dist_run, dist_pack_left, B.sq (hbc.trans hs) (hbc.trans ht)]
    ring

theorem stroke_low {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) :
    Stroke (low tile f a c d) q := by
  have h {s x} (z : low tile f a c d s x) :
      high (fun u v => tile (-v) (-u)) f (-d) (-c) (-a) (-s) x := by
    rcases z with ⟨has, hs, rfl⟩ | ⟨hs, rfl⟩
    · exact Or.inl ⟨neg_le_neg hs, neg_le_neg has, by simp⟩
    · exact Or.inr ⟨neg_le_neg hs, by simp⟩
  intro s t x y hx hy
  rw [B.rev.stroke_high (neg_le_neg hcd) (neg_le_neg hac) (h hx) (h hy)]
  ring

end Route
end OAI.NumberTheory.Transcendence.PeriodBounds.Crossing
