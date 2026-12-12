module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.SquaredDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Transport

/-!
# Squared distance contractions and isometries

Quasi-additive relabelling preserves sq; the actual relabelled raw sequence
is at vanishing sq from legal representatives (stronger: sq for two such
sequences is exactly object sq). This follows from a tie Pythagorean
identity even when one sequence isn't known to have actual cap control.

Also lattice comparator contraction, grade contraction, graph comparator
contraction, forward/backward contractions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : Batch ι} {X Y Z Q K : ι → Type}

namespace Raw

theorem run_trans (e : ∀ i, X i ≃ Y i) (d : ∀ i, Y i ≃ Z i) (x : Raw B X) :
    run (fun i => (e i).trans (d i)) x = run d (run e x) :=
  funext fun i => OAI.NumberTheory.Transcendence.Schanuel.Circuit.run_seq (e i) (d i) (x i)

theorem run_symm_cancel (e : ∀ i, X i ≃ Y i) (x : Raw B X) :
    run (fun i => (e i).symm) (run e x) = x :=
  funext fun i => OAI.NumberTheory.Transcendence.Schanuel.Circuit.run_inv (e i) (x i)

theorem run_anchor [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    (e : ∀ i, X i ≃ Y i) (t : ℝ) :
    run e (anchor B X t) = anchor B Y t :=
  funext fun i => Arena.run_anchor _ (e i) t

theorem sq_run (e : ∀ i, X i ≃ Y i) (x y : Raw B X) :
    sq (run e x) (run e y) = sq x y := by
  simp only [sq, run, OAI.NumberTheory.Transcendence.Schanuel.Circuit.dist_run]

variable [Arena.Facts]

theorem sq_grade (e : ∀ i, X i ≃ Q i × K i) (x y : Raw B X) :
    sq (gradeQ e x) (gradeQ e y) + sq (gradeK e x) (gradeK e y) ≤ sq x y := by
  simp only [sq, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => Arena.dist_grade ..)

theorem sq_gradeQ (e : ∀ i, X i ≃ Q i × K i) (x y : Raw B X) :
    sq (gradeQ e x) (gradeQ e y) ≤ sq x y :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_grade e x y)

theorem sq_gradeK (e : ∀ i, X i ≃ Q i × K i) (x y : Raw B X) :
    sq (gradeK e x) (gradeK e y) ≤ sq x y :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_grade e x y)

variable [∀ i, AddCommGroup (Y i)]

theorem sq_boxQ (f : ∀ i, X i → Y i) (x x' : Raw B X) (y y' : Raw B Y) :
    sq (boxQ f x y) (boxQ f x' y') ≤ sq x x' + sq y y' :=
  (sq_gradeQ _ _ _).trans_eq (sq_pack ..)

theorem sq_forward [∀ i, Alphabet (Y i)] (f : ∀ i, X i → Y i) (u : ℝ) (x x' : Raw B X) :
    sq (forward f u x) (forward f u x') ≤ sq x x' :=
  (sq_boxQ f x x' _ _).trans_eq (by rw [sq_self, add_zero])

end Raw

variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

variable {e : ∀ i, X i ≃ Y i}

namespace Obj

private theorem sq_relabel_le (he : B.QuasiAdditiveEquiv e) (a a' : Obj B X) :
    sq (relabel e a) (relabel e a') ≤ sq a a' := by
  obtain ⟨_, _, ha, ha'⟩ := a.live_rep.bounded.pair a'.live_rep.bounded
  rw [← (a.shows.transit ha he).sq_eq (a'.shows.transit ha' he)]
  exact Raw.sq_forward ..

theorem sq_relabel (he : B.QuasiAdditiveEquiv e) (a a' : Obj B X) :
    sq (relabel e a) (relabel e a') = sq a a' := by
  refine le_antisymm (sq_relabel_le he ..) ?_
  simpa only [relabel_symm_cancel he] using sq_relabel_le he.symm (relabel e a) (relabel e a')

end Obj

namespace Raw

variable {x : Raw B X} {y : Raw B Y} {a : Obj B X}

theorem Shows.tie_run (hx : x.Shows a) (he : B.QuasiAdditiveEquiv e) (hy : y.Shows (Obj.relabel e a)) :
    (Raw.run e x).Tie y := by
  apply Tie.symm
  apply Tie.of_length
  · rw [D, defect_run]
    exact (hx.defect_eq hy he.quasi).trans (Obj.map_relabel he a).vanishes
  · rw [length_run, hx.length_eq, hy.length_eq, Obj.length_relabel he]

theorem Shows.close_run (hx : x.Shows a) (he : B.QuasiAdditiveEquiv e) (hy : y.Shows (Obj.relabel e a)) :
    sq (Raw.run e x) y = 0 := by
  have sz := shows_anchor B Y 0
  have h := (hx.tie_run he hy).py hy.live.bounded sz.live.bounded
  rw [hy.sq_eq sz, ← Obj.relabel_anchor he, Obj.sq_relabel he, ← run_anchor e,
    sq_run, hx.sq_eq (shows_anchor ..)] at h
  linear_combination -h

theorem Shows.sq_run_eq {b : Obj B Y} (hx : x.Shows a) (he : B.QuasiAdditiveEquiv e) (hy : y.Shows b) :
    sq (Raw.run e x) y = Obj.sq (Obj.relabel e a) b := by
  have s := (a.relabel e).shows
  rw [(hx.tie_run he s).py s.live.bounded hy.live.bounded, hx.close_run he s,
    s.sq_eq hy, zero_add]

theorem Shows.sq_two_run {d : ∀ i, Z i ≃ Y i} {z : Raw B Z} {c : Obj B Z}
    (hx : x.Shows a) (he : B.QuasiAdditiveEquiv e) (hz : z.Shows c) (hd : B.QuasiAdditiveEquiv d) :
    sq (Raw.run e x) (Raw.run d z) = Obj.sq (Obj.relabel e a) (Obj.relabel d c) := by
  rw [← sq_run (fun i => (d i).symm), run_symm_cancel, ← run_trans,
    hx.sq_run_eq (he.trans hd.symm) hz, Obj.relabel_trans he hd.symm,
    ← Obj.sq_relabel hd, Obj.relabel_symm_cancel' hd]

end Raw

namespace Obj

variable {e : ∀ i, X i ≃ Q i × K i}

theorem sq_grade (he : Tile e) (a a' : Obj B X) :
    sq (gradeQ e a) (gradeQ e a') + sq (gradeK e a) (gradeK e a') ≤ sq a a' := by
  rw [← (a.shows.gradeQ he).sq_eq (a'.shows.gradeQ he),
    ← (a.shows.gradeK he).sq_eq (a'.shows.gradeK he)]
  exact Raw.sq_grade ..

theorem sq_gradeQ (he : Tile e) (a a' : Obj B X) :
    sq (gradeQ e a) (gradeQ e a') ≤ sq a a' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_grade he a a')

theorem sq_gradeK (he : Tile e) (a a' : Obj B X) :
    sq (gradeK e a) (gradeK e a') ≤ sq a a' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_grade he a a')

variable {f : ∀ i, X i → Y i}

theorem sq_box (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    sq (boxQ f a b) (boxQ f a' b') + sq (boxK f a b) (boxK f a' b') ≤
      sq a a' + sq b b' := by
  rw [boxQ_def, boxQ_def, boxK_def, boxK_def]
  exact (sq_grade Tile.refl ..).trans_eq ((sq_relabel hf.mix ..).trans (sq_pack ..))

theorem sq_boxQ (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    sq (boxQ f a b) (boxQ f a' b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_box hf ..)

theorem sq_boxK (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    sq (boxK f a b) (boxK f a' b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_box hf ..)

theorem sq_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : Obj B X) :
    sq (forward f u a) (forward f u a') ≤ sq a a' := by
  rw [forward_def, forward_def]
  exact (sq_boxQ hf ..).trans_eq (by rw [sq_self, add_zero])

theorem sq_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : Obj B Y) :
    sq (back f l b) (back f l b') ≤ sq b b' := by
  rw [back_def, back_def]
  exact (sq_boxK hf ..).trans_eq (by rw [sq_self, zero_add])

/-- Comparator contraction. -/
theorem sq_compare (a a' b b' : Obj B X) :
    sq (a ⊓ b) (a' ⊓ b') + sq (a ⊔ b) (a' ⊔ b') ≤ sq a a' + sq b b' := by
  simpa only [boxQ_id, boxK_id] using sq_box (f := fun _ => id) .id a a' b b'

theorem sq_inf (a a' b b' : Obj B X) : sq (a ⊓ b) (a' ⊓ b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_compare ..)

theorem sq_sup (a a' b b' : Obj B X) : sq (a ⊔ b) (a' ⊔ b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_compare ..)

theorem sq_inf_left (a a' b : Obj B X) : sq (a ⊓ b) (a' ⊓ b) ≤ sq a a' := by
  simpa using sq_inf a a' b b

theorem sq_sup_left (a a' b : Obj B X) : sq (a ⊔ b) (a' ⊔ b) ≤ sq a a' := by
  simpa using sq_sup a a' b b

theorem sq_clip (l u : ℝ) (a b : Obj B X) :
    sq (clip l u a) (clip l u b) ≤ sq a b :=
  (sq_inf_left ..).trans (sq_sup_left ..)
