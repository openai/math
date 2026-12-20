module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Tap
public import OAI.NumberTheory.RankCircuits.XL.Gal.Gauge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


namespace Tap

variable {p : Nat.Primes} {ι : Type} {R : Subalgebra ℤ_[p] (ι → QL p)}

/-- A value on a sample, with its residue and derivative. -/
structure Tick (T : Tap R) (x : ι → QL p) (a d : ZMod p) : Prop where
  mem : x ∈ R
  reduction (i) : Reduces (x i) a
  eq : T.d x = d

variable {T : Tap R}

namespace Tick

variable {x y : ι → QL p} {a b d e : ZMod p}

lemma match_d (h : T.Tick x a d) (k : T.Tick y b e) (w : ∀ i, x i = y i) : d = e := by
  rw [← h.eq, ← k.eq, funext w]

lemma zero_d (h : T.Tick x a d) (hx : x ∈ T.ker) : d = 0 :=
  h.eq.symm.trans hx.2

protected lemma add (h : T.Tick x a d) (k : T.Tick y b e) :
    T.Tick (fun i => x i + y i) (a+b) (d+e) :=
  ⟨R.add_mem h.mem k.mem, fun i => (h.reduction i).add (k.reduction i),
    (T.add h.mem k.mem).trans (by rw [h.eq, k.eq])⟩

protected lemma neg (h : T.Tick x a d) :
    T.Tick (fun i => -x i) (-a) (-d) :=
  ⟨R.neg_mem h.mem, fun i => (h.reduction i).neg, (T.neg h.mem).trans (by rw [h.eq])⟩

protected lemma sub (h : T.Tick x a d) (k : T.Tick y b e) :
    T.Tick (fun i => x i - y i) (a-b) (d-e) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

protected lemma mul (h : T.Tick x a d) (k : T.Tick y b e) :
    T.Tick (fun i => x i * y i) (a*b) (d*b + a*e) :=
  ⟨R.mul_mem h.mem k.mem, fun i => (h.reduction i).mul (k.reduction i),
    (T.mul h.mem k.mem h.reduction k.reduction).trans (by rw [h.eq, k.eq])⟩

end Tick

variable (T) in
lemma ink_tick (u : ℤ_[p]) :
    T.Tick (fun _ => Gal.ink p u) (PadicInt.toZMod u) 0 :=
  ⟨sample_ink R u, fun _ => ink_reduces _, T.ink u⟩

variable (T) in
lemma zero_tick : T.Tick (fun _ => 0) 0 0 := by simpa using T.ink_tick 0

variable (T) in
lemma one_tick : T.Tick (fun _ => 1) 1 0 := by simpa using T.ink_tick 1

def MTick (T : Tap R) (X : ι → Mat (QL p)) (A D : Mat (ZMod p)) : Prop :=
  ∀ i j, T.Tick (fun k => X k i j) (A i j) (D i j)

def md (T : Tap R) (X : ι → Mat (QL p)) : Mat (ZMod p) :=
  Matrix.of fun i j => T.d (fun k => X k i j)

namespace MTick

variable {X Y : ι → Mat (QL p)} {A B D E : Mat (ZMod p)}

lemma match_d (h : T.MTick X A D) (k : T.MTick Y B E) (w : ∀ i, X i = Y i) : D = E :=
  Matrix.ext fun i j => (h i j).match_d (k i j) (fun _ => by rw [w])

lemma mem (h : T.MTick X A D) : MatIn R X := fun _ _ => (h ..).mem

lemma zero_iff (h : T.MTick X A D) : D = 0 ↔ MatIn T.ker X := by
  constructor
  · rintro rfl i j
    exact ⟨(h i j).mem, (h i j).eq⟩
  · exact fun k => Matrix.ext fun i j => (h i j).zero_d (k ..)

protected lemma add (h : T.MTick X A D) (k : T.MTick Y B E) :
    T.MTick (fun i => X i + Y i) (A+B) (D+E) :=
  fun i j => (h i j).add (k i j)

protected lemma sub (h : T.MTick X A D) (k : T.MTick Y B E) :
    T.MTick (fun i => X i - Y i) (A-B) (D-E) :=
  fun i j => (h i j).sub (k i j)

lemma trace (h : T.MTick X A D) : T.Tick (fun i => (X i).trace) A.trace D.trace := by
  simp only [Matrix.trace_fin_two]
  exact (h 0 0).add (h 1 1)

protected lemma mul (h : T.MTick X A D) (k : T.MTick Y B E) :
    T.MTick (fun i => X i * Y i) (A*B) (D*B + A*E) := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_add_add_comm (D i 0 * _)]
  exact ((h i 0).mul (k 0 j)).add ((h i 1).mul (k 1 j))

protected lemma smul {x : ι → QL p} {a d : ZMod p}
    (hx : T.Tick x a d) (h : T.MTick X A D) :
    T.MTick (fun i => x i • X i) (a • A) (d • A + a • D) :=
  fun i j => hx.mul (h i j)

lemma det_one (h : T.MTick X 1 D) : T.Tick (fun i => (X i).det) 1 D.trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two]
  simpa using ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

end MTick

variable (T)

lemma mat_tick {X : ι → Mat (QL p)} (h : MatIn R X) {A}
    (e : ∀ i, MatRed (X i) A) : T.MTick X A (T.md X) :=
  fun i j => ⟨h i j, fun k => e k i j, rfl⟩

lemma mat_ink (u : Mat ℤ_[p]) :
    T.MTick (fun _ => (Gal.ink p).mapMatrix u) (PadicInt.toZMod.mapMatrix u) 0 :=
  fun _ _ => T.ink_tick _

lemma mat_one : T.MTick (fun _ => 1) 1 0 := by simpa only [map_one] using T.mat_ink 1

end Tap

end OAI.NumberTheory.RankCircuits.XL.Gal
