module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Graded

/-! # Weight filtration on log forms

Forms of weight at most m are sums of words with at most m Dlog letters,
any number of Dx letters, and coefficients in the ring.

For convenient ring arithmetic we work with this predicate on
total forms. It respects the grading and is functorial under
arbitrary prelog maps allowing the calculus.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Diff

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable (D : Diff P)

inductive Weight : ℤ → D.Forms → Prop
  | zero {m} : Weight m 0
  | add {m u v} : Weight m u → Weight m v → Weight m (u + v)
  | one {m} : 0 ≤ m → Weight m 1
  | of_mul {m u} (a : A) : Weight m u → Weight m (D.of a * u)
  | Dx_mul {m u} (a : A) : Weight m u → Weight m (D.Dx a * u)
  | Dlog_mul {m u} (b : P.M) : Weight (m-1) u → Weight m (D.Dlog b * u)

lemma graded : D.cdga.Graded := GA.Exterior.isInternal

namespace Weight

variable {D}
variable {m n : ℤ} {u v : D.Forms}

lemma mono (h : D.Weight m u) (k : m ≤ n) : D.Weight n u := by
  induction h generalizing n with
  | zero => exact .zero
  | add _ _ hu hv => exact .add (hu k) (hv k)
  | one h => exact .one (h.trans k)
  | of_mul a _ hu => exact .of_mul a (hu k)
  | Dx_mul a _ hu => exact .Dx_mul a (hu k)
  | Dlog_mul b _ hu => exact .Dlog_mul b (hu (by omega))

lemma of (a : A) (h : 0 ≤ m) : D.Weight m (D.of a) := by
  rw [← mul_one (D.of a)]
  exact .of_mul _ (.one h)

lemma Dx (a : A) (h : 0 ≤ m) : D.Weight m (D.Dx a) := by
  rw [← mul_one (D.Dx a)]
  exact .Dx_mul _ (.one h)

lemma Dlog (b : P.M) (h : 1 ≤ m) : D.Weight m (D.Dlog b) := by
  rw [← mul_one (D.Dlog b)]
  exact .Dlog_mul _ (.one (by omega))

lemma Dlog_mul_succ (h : D.Weight m u) (b : P.M) :
    D.Weight (m+1) (D.Dlog b * u) :=
  .Dlog_mul _ (h.mono (by omega))

lemma neg (h : D.Weight m u) : D.Weight m (-u) := by
  simpa using h.of_mul (-1)

lemma smul (h : D.Weight m u) (a : A) : D.Weight m (a • u) := by
  rw [D.smul_def]
  exact h.of_mul a

lemma sub (h : D.Weight m u) (k : D.Weight m v) : D.Weight m (u - v) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : D.Weight m u) (k : D.Weight n v) :
    D.Weight (m+n) (u * v) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hu hv => rw [add_mul]; exact hu.add hv
  | one => rw [one_mul]; exact k.mono (by omega)
  | of_mul _ _ hu => rw [mul_assoc]; exact hu.of_mul _
  | Dx_mul _ _ hu => rw [mul_assoc]; exact hu.Dx_mul _
  | Dlog_mul _ _ hu => rw [mul_assoc]; exact .Dlog_mul _ (hu.mono (by omega))

lemma eq_zero (h : D.Weight m u) (k : m < 0) : u = 0 := by
  induction h with
  | zero => rfl
  | add _ _ hu hv => rw [hu k, hv k, add_zero]
  | one => omega
  | of_mul _ _ hu | Dx_mul _ _ hu | Dlog_mul _ _ hu => rw [hu (by omega), mul_zero]

lemma d (h : D.Weight m u) : D.Weight m (D.cdga.d u) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ hu hv => rw [map_add]; exact hu.add hv
  | one => rw [CDGA.d_one]; exact .zero
  | of_mul _ h hu =>
    rw [CDGA.d_mul, d_of, sign_of]
    exact (h.Dx_mul _).add (hu.of_mul _)
  | Dx_mul _ _ hu =>
    rw [CDGA.d_mul, d_Dx, sign_Dx, zero_mul, zero_add, neg_mul]
    exact (hu.Dx_mul _).neg
  | Dlog_mul _ _ hu =>
    rw [CDGA.d_mul, d_Dlog, sign_Dlog, zero_mul, zero_add, neg_mul]
    exact (hu.Dlog_mul _).neg

lemma map {E : Diff Q} {f : A →+* B} {φ : P.Hom Q f}
    (h : D.Weight m u) (k : D.Allows E φ) : E.Weight m (k.map.f u) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ hu hv => rw [map_add]; exact hu.add hv
  | one h => rw [map_one]; exact .one h
  | of_mul _ _ hu => rw [map_mul, k.map_of]; exact hu.of_mul _
  | Dx_mul _ _ hu => rw [map_mul, k.map_Dx]; exact hu.Dx_mul _
  | Dlog_mul _ _ hu => rw [map_mul, k.map_Dlog]; exact hu.Dlog_mul _

lemma proj_min (h : D.Weight m u) (i : ℤ) :
    D.Weight (min m i) (D.graded.proj i u) := by
  induction h generalizing i with
  | zero => rw [map_zero]; exact .zero
  | add _ _ hu hv => rw [map_add]; exact (hu i).add (hv i)
  | one =>
    rw [D.graded.proj_single D.cdga.one_mem]
    split
    · exact .one (by omega)
    · exact .zero
  | of_mul a _ hu =>
    rw [show i = 0+i by omega, D.graded.proj_mul_left (D.of_mem a), zero_add]
    exact (hu i).of_mul _
  | Dx_mul a _ hu =>
    rw [show i = 1+(i-1) by omega, D.graded.proj_mul_left (D.Dx_mem a)]
    exact .Dx_mul _ ((hu _).mono (by omega))
  | Dlog_mul b _ hu =>
    rw [show i = 1+(i-1) by omega, D.graded.proj_mul_left (D.Dlog_mem b)]
    exact .Dlog_mul _ ((hu _).mono (by omega))

lemma proj (h : D.Weight m u) (i : ℤ) :
    D.Weight m (D.graded.proj i u) :=
  (h.proj_min i).mono (min_le_left ..)

end Weight

lemma exists_weight (u : D.Forms) : ∃ m, D.Weight m u := by
  induction u using D.forms_induction with
  | of => exact ⟨0, .of _ le_rfl⟩
  | Dx => exact ⟨0, .Dx _ le_rfl⟩
  | Dlog => exact ⟨1, .Dlog _ le_rfl⟩
  | mul _ _ hu hv => exact ⟨_, hu.choose_spec.mul hv.choose_spec⟩
  | add _ _ hu hv =>
    exact ⟨_, (hu.choose_spec.mono (le_max_left ..)).add
      (hv.choose_spec.mono (le_max_right ..))⟩

lemma weight_mem {i : ℤ} {u : D.Forms} (h : u ∈ D.cdga.deg i) :
    D.Weight i u := by
  have k := (D.exists_weight u).choose_spec.proj_min i
  rw [D.graded.proj_single h, ite_eq_left rfl] at k
  exact k.mono (min_le_right ..)

/-- Weight filtration on a single degree. -/
def weightPiece (i : ℤ) : ℤ →o Submodule A (D.cdga.Piece i) where
  toFun m := {
    carrier := {x | D.Weight m x.val}
    add_mem' := Weight.add
    zero_mem' := .zero
    smul_mem' a _ h := Weight.smul h a
  }
  monotone' _ _ h _ k := Weight.mono k h

lemma mem_weightPiece (i m : ℤ) (x : D.cdga.Piece i) :
    x ∈ D.weightPiece i m ↔ D.Weight m x.val := Iff.rfl

lemma weightPiece_top {i m : ℤ} (h : i ≤ m) :
    D.weightPiece i m = ⊤ :=
  top_unique (fun x _ => (D.weight_mem x.property).mono h)

lemma weightPiece_bot {m : ℤ} (h : m < 0) (i) :
    D.weightPiece i m = ⊥ :=
  bot_unique (fun _ hx => GA.Piece.ext (Weight.eq_zero hx h))

end OAI.NumberTheory.Transcendence.Diff
