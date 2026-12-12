module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.SquaredDistance
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull

/-!
# Contraction and isometry estimates for squared distance
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z Q K : ι → Type}

namespace StateFamily

theorem run_trans (e : ∀ i, X i ≃ Y i) (d : ∀ i, Y i ≃ Z i) (x : StateFamily B X) :
    run (fun i => (e i).trans (d i)) x = run d (run e x) :=
  funext fun i => Circuit.run_seq (e i) (d i) (x i)

theorem run_symm_cancel (e : ∀ i, X i ≃ Y i) (x : StateFamily B X) :
    run (fun i => (e i).symm) (run e x) = x :=
  funext fun i => Circuit.run_inv (e i) (x i)

theorem run_anchor [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    (e : ∀ i, X i ≃ Y i) (t : ℝ) :
    run e (anchor B X t) = anchor B Y t :=
  funext fun i => StateSpace.run_anchor _ (e i) t

theorem sq_run (e : ∀ i, X i ≃ Y i) (x y : StateFamily B X) :
    sq (run e x) (run e y) = sq x y := by
  simp only [sq, run, Circuit.dist_run]

variable [StateSpace.Facts]

theorem sq_grade (e : ∀ i, X i ≃ Q i × K i) (x y : StateFamily B X) :
    sq (gradeQuotient e x) (gradeQuotient e y) + sq (gradeKernel e x) (gradeKernel e y) ≤ sq x y := by
  simp only [sq, ← Scale.eval_add]
  exact B.eval_mono (Eventually.of_forall fun _ => StateSpace.dist_grade ..)

theorem sq_gradeQuotient (e : ∀ i, X i ≃ Q i × K i) (x y : StateFamily B X) :
    sq (gradeQuotient e x) (gradeQuotient e y) ≤ sq x y :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_grade e x y)

theorem sq_gradeKernel (e : ∀ i, X i ≃ Q i × K i) (x y : StateFamily B X) :
    sq (gradeKernel e x) (gradeKernel e y) ≤ sq x y :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_grade e x y)

variable [∀ i, AddCommGroup (Y i)]

theorem sq_graphQuotient (f : ∀ i, X i → Y i) (x x' : StateFamily B X) (y y' : StateFamily B Y) :
    sq (graphQuotient f x y) (graphQuotient f x' y') ≤ sq x x' + sq y y' :=
  (sq_gradeQuotient _ _ _).trans_eq (sq_pack ..)

theorem sq_forward [∀ i, Alphabet (Y i)] (f : ∀ i, X i → Y i) (u : ℝ) (x x' : StateFamily B X) :
    sq (forward f u x) (forward f u x') ≤ sq x x' :=
  (sq_graphQuotient f x x' _ _).trans_eq (by rw [sq_self, add_zero])

end StateFamily

variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

variable {e : ∀ i, X i ≃ Y i}

namespace LimitState

private theorem sq_relabel_le (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    sq (relabel e a) (relabel e a') ≤ sq a a' := by
  obtain ⟨_, _, ha, ha'⟩ := a.live_rep.bounded.pair a'.live_rep.bounded
  rw [← (a.represents.transit ha he).sq_eq (a'.represents.transit ha' he)]
  exact StateFamily.sq_forward ..

theorem sq_relabel (he : B.QuasiAdditiveEquiv e) (a a' : LimitState B X) :
    sq (relabel e a) (relabel e a') = sq a a' := by
  refine le_antisymm (sq_relabel_le he ..) ?_
  simpa only [relabel_symm_cancel he] using sq_relabel_le he.symm (relabel e a) (relabel e a')

end LimitState

namespace StateFamily

variable {x : StateFamily B X} {y : StateFamily B Y} {a : LimitState B X}

theorem Represents.equivalent_run (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a)) :
    (StateFamily.run e x).Equivalent y := by
  apply Equivalent.symm
  apply Equivalent.of_length
  · rw [D, defect_run]
    exact (hx.defect_eq hy he.quasi).trans (LimitState.map_relabel he a).vanishes
  · rw [length_run, hx.length_eq, hy.length_eq, LimitState.length_relabel he]

theorem Represents.close_run (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : y.Represents (LimitState.relabel e a)) :
    sq (StateFamily.run e x) y = 0 := by
  have sz := represents_anchor B Y 0
  have h := (hx.equivalent_run he hy).sq_eq_add hy.live.bounded sz.live.bounded
  rw [hy.sq_eq sz, ← LimitState.relabel_anchor he, LimitState.sq_relabel he, ← run_anchor e,
    sq_run, hx.sq_eq (represents_anchor ..)] at h
  linear_combination -h

theorem Represents.sq_run_eq {b : LimitState B Y} (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hy : y.Represents b) :
    sq (StateFamily.run e x) y = LimitState.sq (LimitState.relabel e a) b := by
  have s := (a.relabel e).represents
  rw [(hx.equivalent_run he s).sq_eq_add s.live.bounded hy.live.bounded, hx.close_run he s,
    s.sq_eq hy, zero_add]

theorem Represents.sq_two_run {d : ∀ i, Z i ≃ Y i} {z : StateFamily B Z} {c : LimitState B Z}
    (hx : x.Represents a) (he : B.QuasiAdditiveEquiv e) (hz : z.Represents c) (hd : B.QuasiAdditiveEquiv d) :
    sq (StateFamily.run e x) (StateFamily.run d z) = LimitState.sq (LimitState.relabel e a) (LimitState.relabel d c) := by
  rw [← sq_run (fun i => (d i).symm), run_symm_cancel, ← run_trans,
    hx.sq_run_eq (he.trans hd.symm) hz, LimitState.relabel_trans he hd.symm,
    ← LimitState.sq_relabel hd, LimitState.relabel_symm_cancel' hd]

end StateFamily

namespace LimitState

variable {e : ∀ i, X i ≃ Q i × K i}

theorem sq_grade (he : Tile e) (a a' : LimitState B X) :
    sq (gradeQuotient e a) (gradeQuotient e a') + sq (gradeKernel e a) (gradeKernel e a') ≤ sq a a' := by
  rw [← (a.represents.gradeQuotient he).sq_eq (a'.represents.gradeQuotient he),
    ← (a.represents.gradeKernel he).sq_eq (a'.represents.gradeKernel he)]
  exact StateFamily.sq_grade ..

theorem sq_gradeQuotient (he : Tile e) (a a' : LimitState B X) :
    sq (gradeQuotient e a) (gradeQuotient e a') ≤ sq a a' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_grade he a a')

theorem sq_gradeKernel (he : Tile e) (a a' : LimitState B X) :
    sq (gradeKernel e a) (gradeKernel e a') ≤ sq a a' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_grade he a a')

variable {f : ∀ i, X i → Y i}

theorem sq_box (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (graphQuotient f a b) (graphQuotient f a' b') + sq (graphKernel f a b) (graphKernel f a' b') ≤
      sq a a' + sq b b' := by
  rw [graphQuotient_def, graphQuotient_def, graphKernel_def, graphKernel_def]
  exact (sq_grade Tile.refl ..).trans_eq ((sq_relabel hf.mix ..).trans (sq_pack ..))

theorem sq_graphQuotient (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (graphQuotient f a b) (graphQuotient f a' b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_box hf ..)

theorem sq_graphKernel (hf : B.QuasiAdditive f) (a a' : LimitState B X) (b b' : LimitState B Y) :
    sq (graphKernel f a b) (graphKernel f a' b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_box hf ..)

theorem sq_forward (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    sq (forward f u a) (forward f u a') ≤ sq a a' := by
  rw [forward_def, forward_def]
  exact (sq_graphQuotient hf ..).trans_eq (by rw [sq_self, add_zero])

theorem sq_back (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    sq (back f l b) (back f l b') ≤ sq b b' := by
  rw [back_def, back_def]
  exact (sq_graphKernel hf ..).trans_eq (by rw [sq_self, zero_add])

/-- Comparator contraction. -/
theorem sq_compare (a a' b b' : LimitState B X) :
    sq (a ⊓ b) (a' ⊓ b') + sq (a ⊔ b) (a' ⊔ b') ≤ sq a a' + sq b b' := by
  simpa only [graphQuotient_id, graphKernel_id] using sq_box (f := fun _ => id) .id a a' b b'

theorem sq_inf (a a' b b' : LimitState B X) : sq (a ⊓ b) (a' ⊓ b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_compare ..)

theorem sq_sup (a a' b b' : LimitState B X) : sq (a ⊔ b) (a' ⊔ b') ≤ sq a a' + sq b b' :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_compare ..)

theorem sq_inf_left (a a' b : LimitState B X) : sq (a ⊓ b) (a' ⊓ b) ≤ sq a a' := by
  simpa using sq_inf a a' b b

theorem sq_sup_left (a a' b : LimitState B X) : sq (a ⊔ b) (a' ⊔ b) ≤ sq a a' := by
  simpa using sq_sup a a' b b

theorem sq_clip (l u : ℝ) (a b : LimitState B X) :
    sq (clip l u a) (clip l u b) ≤ sq a b :=
  (sq_inf_left ..).trans (sq_sup_left ..)
