module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Station
public import Mathlib.Algebra.Polynomial.Degree.Operations

import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeAlgebra
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Sum
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds

/-!
# Degrees and filtrations through station matrices

A general budget: increasing multiplicative filtration on a commutative ring,
with unit at level 0. Examples include degree in one or several variables,
power/multiple denominators, and nonarchimedean bounds. Use coefficientwise
on series. Account through commands, station steps and tape.

* `Instr.fee_mat`, `Station.fee_mat`
* `Station.degree_program`, `Station.degree_gate` and similar
* state variable degree for instruction polynomial (`Instr.degree_poly`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open PolyAction
open scoped Matrix Kronecker

variable {T F Sh ι K L σ : Type}

lemma PM.exp_degree_le {d : ℕ} (i : PM T F d) : i.exp.degree ≤ 2 * d := by
  rw [PM.exp, Finsupp.degree_sumElim, two_mul]
  exact Nat.add_le_add i.1.le i.2.le

/-- A bundled filtration in additive subgroups, for degree and other bounds. -/
structure Fee (K : Type) [CommRing K] where
  level : ℕ → AddSubgroup K
  mono : Monotone level
  unit : (1 : K) ∈ level 0
  prod {a b} {x y : K} : x ∈ level a → y ∈ level b → x*y ∈ level (a+b)

namespace Fee

variable [CommRing K] [CommRing L]

/-- Scalar meeting the bound. -/
def Hit (f : Fee K) (a : ℕ) (x : K) : Prop := x ∈ f.level a

lemma zero (f : Fee K) {a} : f.Hit a 0 := (f.level a).zero_mem
lemma one (f : Fee K) {a} : f.Hit a 1 := f.mono a.zero_le f.unit

variable {f : Fee K} {a b c : ℕ} {x y : K}

lemma Hit.add (h : f.Hit a x) (g : f.Hit a y) : f.Hit a (x+y) := (f.level a).add_mem h g

lemma Hit.mul (h : f.Hit a x) (g : f.Hit b y) : f.Hit (a+b) (x*y) := f.prod h g

lemma Hit.up (h : f.Hit a x) (e : a ≤ b) : f.Hit b x := f.mono e h

lemma Hit.mul' (h : f.Hit a x) (g : f.Hit b y) (e : a+b ≤ c) : f.Hit c (x*y) :=
  (h.mul g).up e

lemma hit_sum {s : Finset ι} {z : ι → K} (h : ∀ i ∈ s, f.Hit a (z i)) :
    f.Hit a (∑ i ∈ s, z i) := (f.level a).sum_mem h

def Mat {I J : Type} (f : Fee K) (a : ℕ) (A : Matrix I J K) : Prop :=
  ∀ i j, f.Hit a (A i j)

namespace Mat

variable {I J H G : Type} {A : Matrix I J K}

lemma up (h : f.Mat a A) (e : a ≤ b) : f.Mat b A :=
  fun i j => (h i j).up e

lemma mul [Fintype J] {B : Matrix J H K} (h : f.Mat a A) (g : f.Mat b B) :
    f.Mat (a+b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact hit_sum fun k _ => (h i k).mul (g k j)

lemma one [DecidableEq I] : f.Mat a (1 : Matrix I I K) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact f.one
  · exact f.zero

lemma kron {B : Matrix H G K} (h : f.Mat a A) (g : f.Mat b B) :
    f.Mat (a+b) (A ⊗ₖ B) :=
  fun i j => (h i.1 j.1).mul (g i.2 j.2)

end Mat

/-! ### Polynomial fees -/

open MvPolynomial

variable (K σ) in
/-- Total degree. -/
def mvDegree : Fee (MvPolynomial σ K) where
  level a := {
    carrier := {x | x.totalDegree ≤ a}
    zero_mem' := by simp
    neg_mem' := fun {x} h => show (-x).totalDegree ≤ _ by simpa using h
    add_mem' := fun h g => (totalDegree_add ..).trans (max_le h g)
  }
  mono := fun _ _ h _ g => le_trans g h
  unit := show totalDegree _ ≤ 0 by simp
  prod := fun h g => (totalDegree_mul ..).trans (Nat.add_le_add h g)

variable (K) in
/-- Univariate degree. -/
def degree : Fee (Polynomial K) where
  level a := {
    carrier := {x | x.natDegree ≤ a}
    zero_mem' := by simp
    neg_mem' := fun {x} h => show (-x).natDegree ≤ _ by simpa using h
    add_mem' := fun h g => (Polynomial.natDegree_add_le ..).trans (max_le h g)
  }
  mono := fun _ _ h _ g => le_trans g h
  unit := show Polynomial.natDegree _ ≤ 0 by simp
  prod := fun h g => Polynomial.natDegree_mul_le.trans (Nat.add_le_add h g)

variable (σ) in
/-- Coefficientwise fee. -/
def polynomial (f : Fee K) : Fee (MvPolynomial σ K) where
  level a := {
    carrier := {x | ∀ n, f.Hit a (coeff n x)}
    zero_mem' := fun n => by rw [coeff_zero_apply]; exact f.zero
    neg_mem' := fun h n => by rw [coeff_neg_apply]; exact (f.level a).neg_mem (h n)
    add_mem' := fun h g n => by rw [coeff_add_apply]; exact (h n).add (g n)
  }
  mono := fun _ _ h _ g n => (g n).up h
  unit := fun n => by
    classical
    rw [coeff_one_apply]
    split
    · exact f.one
    · exact f.zero
  prod := fun h g n => by
    classical
    rw [coeff_mul_apply]
    exact hit_sum fun i _ => (h i.1).mul (g i.2)

lemma polynomial_X (f : Fee K) (i : σ) : (f.polynomial σ).Hit 0 (X i) := by
  classical
  change ∀ n, f.Hit 0 (coeff n (X i))
  intro n
  rw [coeff_X_apply]
  split
  · exact f.one
  · exact f.zero

lemma Hit.polynomial_C (h : f.Hit a x) : (f.polynomial σ).Hit a (C x) := by
  classical
  change ∀ n, f.Hit a (coeff n (C x : MvPolynomial σ K))
  intro n
  rw [coeff_C_apply]
  split
  · exact h
  · exact f.zero

/-- Coefficientwise on power series. -/
def series (f : Fee K) : Fee (PowerSeries K) where
  level a := {
    carrier := {x | ∀ n, f.Hit a (PowerSeries.coeff n x)}
    zero_mem' := fun n => by rw [map_zero]; exact f.zero
    neg_mem' := fun h n => by rw [map_neg]; exact (f.level a).neg_mem (h n)
    add_mem' := fun h g n => by rw [map_add]; exact (h n).add (g n)
  }
  mono := fun _ _ h _ g n => (g n).up h
  unit := fun n => by
    rw [PowerSeries.coeff_one]
    split
    · exact f.one
    · exact f.zero
  prod := fun h g n => by
    rw [PowerSeries.coeff_mul]
    exact hit_sum fun i _ => (h i.1).mul (g i.2)

lemma Hit.series_C (h : f.Hit a x) : f.series.Hit a (PowerSeries.C x) := by
  intro n
  rw [PowerSeries.coeff_C]
  split
  · exact h
  · exact f.zero

end Fee

/-! ### Instructions -/

variable [CommRing K] [CommRing L] {D : ℕ}

namespace Instr

variable [Fintype F] (op : Op T F)
  {f : Fee K} {I : Instr F K} {a : K}

lemma fee_action₁ (hr : ∀ i, f.Hit D (I.r i)) (hb : f.Hit D I.b)
    (hw : ∀ i, f.Hit D (I.w i)) (ha : f.Hit D a)
    {c : ℕ} {x : F ⊕ T ⊕ F → K} (hx : ∀ i, f.Hit c (x i)) (i) :
    f.Hit (c + 2*D) (I.action₁ op a x i) := by
  have hx' (i) := (hx i).up (show c ≤ c + 2*D by omega)
  cases op <;> cases i <;> simp only [action₁, action, Compiler.Cmd.act,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr] <;>
    first | exact hx' _ | split | skip
  all_goals try exact hx' _
  · have hread : f.Hit (D+c) (I.read (x ∘ Sum.inl)) :=
      (Fee.hit_sum (fun j _ => (hr j).mul (hx (.inl j)))).add (hb.up (by omega))
    exact (hx' _).add (ha.mul' hread (by omega))
  · exact (hx' _).add ((ha.mul (hx _)).mul' (hw _) (by omega))
  · exact (hx' _).add (ha.up (by omega))
  · exact ha.mul' (hx _) (by omega)

open MvPolynomial

lemma degree_poly (I : Instr F K) (a : K) (i) :
    (I.poly op a i).totalDegree ≤ 1 := by
  exact fee_action₁ op (f := Fee.mvDegree K _) (D := 0) (I := I.map C)
    (fun _ => (totalDegree_C _).le) (totalDegree_C _).le
    (fun _ => (totalDegree_C _).le) (totalDegree_C a).le
    (c := 1) (x := X)
    (fun j => show (X (R := K) j).totalDegree ≤ 1 by
      simpa [MvPolynomial.X] using (totalDegree_monomial_le (Finsupp.single j 1) (1 : K))) i

lemma fee_poly (hr : ∀ i, f.Hit D (I.r i)) (hb : f.Hit D I.b)
    (hw : ∀ i, f.Hit D (I.w i)) (ha : f.Hit D a) (i) :
    (f.polynomial _).Hit (2*D) (I.poly op a i) := by
  simpa only [zero_add, poly] using
    fee_action₁ op (I := I.map C)
      (fun i => (hr i).polynomial_C) hb.polynomial_C
      (fun i => (hw i).polynomial_C) ha.polynomial_C (f.polynomial_X) i

lemma fee_mat (hr : ∀ i, f.Hit D (I.r i)) (hb : f.Hit D I.b)
    (hw : ∀ i, f.Hit D (I.w i)) (ha : f.Hit D a) (d e : ℕ) :
    f.Mat (4*d*D) (I.mat op a d e) := by
  intro i j
  rw [mat, Matrix.transpose_apply, subMat_apply]
  refine (coeff_monoEval_graded (fun m => f.Hit (m.degree * (2*D)))
    (fun _ => f.zero) f.one (fun h g => h.add g)
    (fun h g => by rw [map_add, add_mul]; exact h.mul g)
    (fun i n => by
      have h : ∀ n, f.Hit (2*D) (coeff n (I.poly op a i)) := fee_poly op hr hb hw ha i
      simpa using h n) j.exp i.exp).up ?_
  calc j.exp.degree * (2*D) ≤ 2*d * (2*D) := Nat.mul_le_mul_right _ j.exp_degree_le
       _ = _ := by ring

lemma degree_mat {I : Instr F (MvPolynomial σ K)} {a : MvPolynomial σ K}
    (hr : ∀ i, (I.r i).totalDegree ≤ D) (hb : I.b.totalDegree ≤ D)
    (hw : ∀ i, (I.w i).totalDegree ≤ D) (ha : a.totalDegree ≤ D) (d e : ℕ) (i j) :
    (I.mat op a d e i j).totalDegree ≤ 4*d*D :=
  fee_mat op (f := Fee.mvDegree K σ) (I := I) hr hb hw ha d e i j

end Instr

/-! ### Tapes -/

namespace Fee.Mat

variable {f : Fee K} {I J H G V W : Type}

lemma layout {A : Matrix (I × V × H) (J × W × G) K} (h : f.Mat D A) :
    f.Mat D (layout A) :=
  fun i j => h (i.1.1,i.1.2,i.2) (j.1.1,j.1.2,j.2)

lemma convolution {A : Matrix I J (PowerSeries K)} (h : f.series.Mat D A) (p q : ℕ) :
    f.Mat D (conv p q A) := by
  intro i j
  rw [conv, Matrix.of_apply]
  split
  · exact h i.2 j.2 _
  · exact f.zero

lemma sandwich [Fintype I] [DecidableEq I] {A : Matrix I J (PowerSeries K)}
    (h : f.series.Mat D A) {m i c : ℕ} {t : Tape K}
    (ht : f.Mat c (t.shifts m i t.depth)) :
    f.Mat (c+D) (t.sandwich m i A) :=
  (ht.kron (.one (a := 0))).mul (h.convolution _ _)

end Fee.Mat

/-! ### Stations -/

namespace Station

/-- Fee bound on the fixed station data. -/
structure LowFee (s : Station T F Sh ι K) (f : Fee K) (B : ℕ) : Prop where
  rd : ∀ i, f.Hit B (s.rd i)
  wd : ∀ i, f.Hit B (s.wd i)
  lbl : ∀ i, f.Hit B (s.lbl i)
  proj : ∀ i, f.Mat B (s.D i)

variable {f : Fee K} {B : ℕ}

omit [CommRing L] in
lemma lowFee_map (s : Station T F Sh ι L) {g : L → K}
    (hg : ∀ x, f.Hit B (g x)) :
    (s.map g).LowFee f B :=
  ⟨fun _ => hg _, fun _ => hg _, fun _ => hg _, fun _ _ _ => hg _⟩

lemma lowFee_change (s : Station T F Sh ι (PowerSeries L)) {g : L →+* K}
    (hg : ∀ x, f.Hit B (g x)) :
    (s.change g).LowFee f.series B :=
  lowFee_map s fun x n => by rw [PowerSeries.coeff_map]; exact hg _

variable [Fintype T] [Fintype F] [Fintype ι] {z : T → K} {a : ℕ → K}

lemma fee_mat {s : Station T F Sh ι K} (hs : s.LowFee f B) (hz : ∀ i, f.Hit D (z i))
    (op : Op T F) {u : K} (hu : f.Hit D u) (d e : ℕ) :
    f.Mat (B + 4*d*(B+D)) (s.mat z op u d e) := by
  intro i j
  rw [mat, Matrix.sum_apply]
  refine Fee.hit_sum fun r _ => (hs.proj r).kron ?_ i j
  apply Instr.fee_mat
  · exact fun k => (hs.rd _).up (by omega)
  · exact (Fee.hit_sum fun k _ => (hs.rd _).mul (hz k)).add ((hs.lbl _).up (by omega))
  · exact fun k => (hs.wd _).up (by omega)
  · exact hu.up (by omega)

lemma fee_steps {s : Station T F Sh ι K} (hs : s.LowFee f B) (hz : ∀ i, f.Hit D (z i))
    (sc : Script T F) (d i : ℕ) (ha : f.Hit D (a i)) :
    f.Mat (B + 4 * width d i * (B+D)) (s.steps z sc a d i) :=
  (fee_mat hs hz (sc.op i) ha _ _).layout

variable {s : Station T F Sh ι (PowerSeries K)}

lemma fee_program (hs : s.LowFee f.series B) (hz : ∀ i, f.Hit D (z i))
    (sc : Script T F) (d i : ℕ) (ha : f.Hit D (a i)) :
    f.series.Mat (B + 4 * width d i * (B+D)) (s.program z sc a d i) :=
  fee_steps hs (fun i => (hz i).series_C) sc d i ha.series_C

lemma fee_program_change (s : Station T F Sh ι (PowerSeries L)) {g : L →+* K}
    (hg : ∀ x, f.Hit 0 (g x)) (hz : ∀ i, f.Hit D (z i))
    (sc : Script T F) (d i : ℕ) (ha : f.Hit D (a i)) :
    f.series.Mat (4 * width d i * D) ((s.change g).program z sc a d i) := by
  simpa only [zero_add] using fee_program (s.lowFee_change hg) hz sc d i ha

section
variable [Fintype Sh] [DecidableEq T] [DecidableEq F] [DecidableEq Sh]

lemma fee_gate (hs : s.LowFee f.series B) (hz : ∀ i, f.Hit D (z i))
    (sc : Script T F) (ha : ∀ i < sc.len, f.Hit D (a i)) (d : ℕ)
    {t : Tape K} {m c : ℕ} (ht : ∀ i < sc.len, f.Mat c (t.shifts m i t.depth)) :
    f.Mat (sc.len*(c+B) + 4 * width d sc.len * (B+D)) (s.gate z sc a d t m) := by
  suffices ∀ n ≤ sc.len, f.Mat (n*(c+B) + 4 * width d n * (B+D))
      (t.gate m n (s.program z sc a d)) from this _ le_rfl
  intro n hn
  induction n with
  | zero => rw [Tape.gate_zero]; exact .one
  | succ i ih =>
    rw [Tape.gate_succ]
    refine (((fee_program hs hz sc d i (ha i hn)).sandwich (ht i hn)).layout.mul
      (ih (by omega))).up ?_
    rw [width_succ]
    exact le_of_eq (by ring)

lemma fee_gate_change (s : Station T F Sh ι (PowerSeries L)) {g : L →+* K}
    (hg : ∀ x, f.Hit 0 (g x)) (hz : ∀ i, f.Hit D (z i))
    (sc : Script T F) (ha : ∀ i < sc.len, f.Hit D (a i)) (d : ℕ) (t : Tape L) (m : ℕ) :
    f.Mat (4 * width d sc.len * D) ((s.change g).gate z sc a d (t.map g) m) := by
  simpa only [zero_add, mul_zero] using fee_gate (s.lowFee_change hg) hz sc ha d
    (t := t.map g) (m := m) (c := 0) (fun i _ => by
      rw [← Tape.map_shifts]; exact fun _ _ => hg _)

end

/-! ### Degree consequences -/

section
open MvPolynomial

variable {z : T → MvPolynomial σ K} {a : ℕ → MvPolynomial σ K}

lemma degree_mat (s : Station T F Sh ι K)
    (hz : ∀ i, (z i).totalDegree ≤ D) (op : Op T F)
    {u : MvPolynomial σ K} (hu : u.totalDegree ≤ D) (d e : ℕ) (i j) :
    ((s.map C).mat z op u d e i j).totalDegree ≤ 4*d*D := by
  simpa only [zero_add] using!
    fee_mat (s.lowFee_map (f := Fee.mvDegree K σ) (g := C) (fun _ => (totalDegree_C _).le))
      hz op hu d e i j

lemma degree_steps (s : Station T F Sh ι K)
    (hz : ∀ i, (z i).totalDegree ≤ D) (sc : Script T F)
    (d i : ℕ) (ha : (a i).totalDegree ≤ D) (j k) :
    ((s.map C).steps z sc a d i j k).totalDegree ≤ 4 * width d i * D := by
  rw [steps, layout_apply]
  exact degree_mat s hz _ ha _ _ _ _

variable (s : Station T F Sh ι (PowerSeries K))

lemma degree_program (hz : ∀ i, (z i).totalDegree ≤ D) (sc : Script T F)
    (d i : ℕ) (ha : (a i).totalDegree ≤ D) (j k n) :
    (PowerSeries.coeff n ((s.change C).program z sc a d i j k)).totalDegree
      ≤ 4 * width d i * D :=
  s.fee_program_change (f := Fee.mvDegree K σ) (g := C) (fun _ => (totalDegree_C _).le)
    hz sc d i ha j k n

variable [Fintype Sh] [DecidableEq T] [DecidableEq F] [DecidableEq Sh]

lemma degree_gate (hz : ∀ i, (z i).totalDegree ≤ D) (sc : Script T F)
    (ha : ∀ i < sc.len, (a i).totalDegree ≤ D) (d : ℕ) (t : Tape K) (m : ℕ) (i j) :
    ((s.change C).gate z sc a d (t.map C) m i j).totalDegree ≤ 4 * width d sc.len * D :=
  s.fee_gate_change (f := Fee.mvDegree K σ) (g := C) (fun _ => (totalDegree_C _).le)
    hz sc ha d t m i j

end

section
open Polynomial
variable (s : Station T F Sh ι (PowerSeries K))
  {z : T → Polynomial K} {a : ℕ → Polynomial K}

lemma natDegree_program (hz : ∀ i, (z i).natDegree ≤ D) (sc : Script T F)
    (d i : ℕ) (ha : (a i).natDegree ≤ D) (j k n) :
    (PowerSeries.coeff n ((s.change C).program z sc a d i j k)).natDegree
      ≤ 4 * width d i * D :=
  s.fee_program_change (f := Fee.degree K) (g := C) (fun _ => (natDegree_C _).le)
    hz sc d i ha j k n

variable [Fintype Sh] [DecidableEq T] [DecidableEq F] [DecidableEq Sh]

lemma natDegree_gate (hz : ∀ i, (z i).natDegree ≤ D) (sc : Script T F)
    (ha : ∀ i < sc.len, (a i).natDegree ≤ D) (d : ℕ) (t : Tape K) (m : ℕ) (i j) :
    ((s.change C).gate z sc a d (t.map C) m i j).natDegree ≤ 4 * width d sc.len * D :=
  s.fee_gate_change (f := Fee.degree K) (g := C) (fun _ => (natDegree_C _).le)
    hz sc ha d t m i j

end

end Station

end OAI.NumberTheory.Transcendence.MumfordTate.L
