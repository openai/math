module

public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center

/-!
# Spectator accounting

Metric bookkeeping including dilution. As in
`OAI.NumberTheory.Transcendence.Schanuel.{Pairing.Incubate,EllipticTest.Pass}`. Here the ambient rig
needn't be nice; instead we keep track of balance with respect to
the base point. See also `Circuit.Particle` (particle step; e.g.
`Extracts.step`).
Series credits in `Syntax`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit
open scoped unitInterval

variable {R : Type*} [GateSystem R] {S : R → Type*} [Wires S]
  [∀ A, MetricSpace (S A)] [IsometricGates S] [Anchor S]
  {A B : R}

/-- Spectator cost. -/
structure Meter (x : S A) (r M : ℝ) : Prop where
  balanced : Balanced (basePt A) x
  sq : dist x (basePt A) ^ 2 = r
  bound : dist x (basePt A) ≤ M

namespace Meter

variable {x : S A} {y : S B} {r M s N : ℝ}

omit [IsometricGates S] in
lemma bound_nonneg (h : Meter x r M) : 0 ≤ M := dist_nonneg.trans h.bound

omit [IsometricGates S] in
lemma mono (h : Meter x r M) (l : M ≤ N) : Meter x r N :=
  ⟨h.balanced, h.sq, h.bound.trans l⟩

omit [IsometricGates S] in
lemma base (A : R) : Meter (basePt A : S A) 0 0 :=
  ⟨.refl _, by simp, by simp⟩

lemma ride (h : Meter x r M) (g : A ⇝ B)
    (hg : run g (basePt A : S A) = basePt B) :
    Meter (run g x) r M := by
  constructor <;> rw [← hg]
  · exact h.balanced.run g
  · rw [dist_run, h.sq]
  · rw [dist_run]
    exact h.bound

variable [∀ A, Space (S A)]

lemma pack (h : Meter x r M) (k : Meter y s N) :
    Meter (x ⊠ y) (r+s) (M+N) := by
  constructor <;> rw [Anchor.base_pair]
  · exact h.balanced.pack k.balanced
  · rw [h.balanced.symm.sq_pack_left, h.sq, k.sq]
  · exact (dist_pack_le ..).trans (add_le_add h.bound k.bound)

lemma cost (h : Meter x r M) (k : Meter y s N) :
    dist (x ⊠ basePt B) (basePt A ⊠ y) ^ 2 = r+s := by
  rw [h.balanced.symm.sq_pack_left, h.sq, dist_comm _ y, k.sq]

lemma reach (h : Meter x r M) (t : I) :
    Meter (chord (basePt A) x t) ((t:ℝ)^2*r) (t*M) where
  balanced := by
    simpa using (Balanced.refl (basePt A)).chord h.balanced t
  sq := by rw [dist_chord_left, mul_pow, dist_comm, h.sq]
  bound := by
    rw [dist_chord_left, dist_comm]
    exact mul_le_mul_of_nonneg_left h.bound t.2.1

lemma blend (h : Meter x r M) (k : Meter y s M) (t : I) :
    Meter (chord (x ⊠ basePt B) (basePt A ⊠ y) t) ((1-(t:ℝ))^2*r + (t:ℝ)^2*s) M := by
  rw [chord_pack']
  have g := (h.reach (unitInterval.symm t)).pack (k.reach t)
  rw [chord_symm] at g
  rw [unitInterval.coe_symm_eq, show (1-(t:ℝ))*M + t*M = M by ring] at g
  exact g

lemma dilute (h : Meter x r M) :
    Meter (chord (x ⊠ basePt A) (basePt A ⊠ x) halfTime) (r/2) (3/4 * M) := by
  have g := h.blend h halfTime
  rw [coe_halfTime, show (1-1/2)^2*r + (1/2)^2*r = r/2 by ring] at g
  refine ⟨g.balanced, g.sq, ?_⟩
  have := h.bound_nonneg
  apply le_of_sq_le_sq _ (by positivity)
  rw [g.sq, ← h.sq]
  linarith only [pow_le_pow_left₀ dist_nonneg h.bound 2, sq_nonneg M]

end Meter

end OAI.NumberTheory.Transcendence.VolumeComparison
