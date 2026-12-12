module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Tail
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Lattice

/-!
# Two-sided truncation on a shifted lattice

Fee = cost of clipping = smallest distance to an allowed strip.
Equivalently, hypotenuse of the two oriented tails.

With strike convention at negative input this gives `Tail` (local,
not a global instance), plus W and market compatibility. On a
complete book these fees always vanish at large strikes in the
limit; what is important is controlling this uniformly.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open CAT
open scoped unitInterval

variable {X : Type*} [Lattice X] [Book X]

lemma clip_time_strip (x y : X) (s t : ℝ) :
    Strip (clip x y s) (clip x y t) |s-t| := by
  have h (s t : ℝ) : clip x y s ≤ shift (clip x y t) |s-t| := by
    have b := abs_sub_le_iff.mp (le_refl |s-t|)
    rw [clip, clip, shift_sup, shift_inf, shift_shift, shift_shift]
    exact sup_le_sup (inf_le_inf (le_shift _ (abs_nonneg _))
      (shift_mono_right _ (by linarith))) (shift_mono_right _ (by linarith))
  exact ⟨h s t, by rw [abs_sub_comm]; exact h t s⟩

variable [MetricSpace X] [Priced X] {x y z : X} {s : ℝ}

lemma dist_clip_comm (x y : X) (hs : 0 ≤ s) :
    dist x (clip x y s) = dist y (clip y x s) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_clip_sq x y hs, dist_clip_sq y x hs, add_comm]

lemma clip_nearest (h : Strip z y s) (x : X) : dist x (clip x y s) ≤ dist x z := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_clip_sq x y h.nonneg, dist_sq_tail]
  refine add_le_add (pow_le_pow_left₀ (tail_nonneg ..) ?_ _)
    (pow_le_pow_left₀ (tail_nonneg ..) ?_ _)
  · simpa [tail_shift_right] using tail_mono_right x h.2 s
  · simpa [tail_shift_left] using tail_anti_left h.1 x 0

lemma dist_clip_le_of_strip (x y : X) {z w : X} (h : Strip z w s) :
    dist x (clip x y s) ≤ dist x z + dist y w := by
  apply (clip_nearest (clip_strip z y h.nonneg) x).trans
  refine (dist_triangle _ z _).trans (add_le_add le_rfl ?_)
  rw [dist_clip_comm _ _ h.nonneg]
  exact clip_nearest h.symm y

variable [sp : CAT.Space X]

@[implicit_reducible] def clipTail : Tail X where
  tailNorm x y s := dist x (clip x y (max s 0))
  tailNorm_nonneg _ _ _ := dist_nonneg
  tailNorm_comm _ _ _ := dist_clip_comm _ _ (le_max_right ..)
  tailNorm_antitone x y _ _ le :=
    clip_nearest ((clip_strip x y (le_max_right ..)).mono (max_le_max_right _ le)) x
  tailNorm_of_nonpos x y s hs := by
    rw [max_eq_right hs, clip]
    simp
  tailNorm_lip x y s t := by
    rw [dist_comm x, dist_comm x]
    apply (abs_dist_sub_le ..).trans
    exact (clip_time_strip ..).dist_le.trans (abs_max_sub_max_le_abs ..)
  tailNorm_triangle x y z s t hs ht := by
    rw [max_eq_left hs, max_eq_left ht, max_eq_left (add_nonneg hs ht), dist_clip_comm y z ht]
    exact dist_clip_le_of_strip x z ((clip_strip x y hs).trans (clip_strip z y ht).symm)
  tailNorm_chord_le x y z w s t hs ht r := by
    have h := (clip_strip x z hs).chord (clip_strip y w ht) r
    rw [max_eq_left h.nonneg, max_eq_left hs, max_eq_left ht]
    exact (clip_nearest h _).trans (dist_chord_le ..)

attribute [local instance] clipTail

lemma tailNorm_clip_def (x y : X) (s : ℝ) :
    @tailNorm X _ sp clipTail x y s = dist x (clip x y (max s 0)) := rfl

lemma clipWTail [WSpace X] [CompleteSpace X] [WOrder X] : WTail X where
  tailNorm_wCenter_le u v s := by
    let w : C(Circle, X) := ⟨fun z => clip (u z) (v z) (max s 0), by fun_prop⟩
    have h (z) : Strip (w z) (v z) (max s 0) := clip_strip _ _ (le_max_right ..)
    exact (clip_nearest (strip_wCenter h) (wCenter u)).trans (dist_wCenter_le u w)

open Circuit

variable {R : Type*} [GateSystem R]

lemma clipMassTail (V : R → Type*) [Wires V]
    [∀ A, Lattice (V A)] [∀ A, Book (V A)] [∀ A, MetricSpace (V A)] [∀ A, Priced (V A)]
    [∀ A, CAT.Space (V A)] [LatticeAction V] [IsometricGates V] : MassTail V where
  tailNorm_run _ _ _ _ := by
    rw [tailNorm_clip_def, tailNorm_clip_def, ← LatticeAction.run_clip, dist_run]
  tailNorm_pack_right _ _ _ _ := by
    rw [tailNorm_clip_def, tailNorm_clip_def, ← LatticeAction.clip_pack, dist_pack_right]

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
