module

public import OAI.NumberTheory.Transcendence.Shared.SpecCycle
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Ring.NegOnePow

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Weil

open SpecCycle

/-- Scale of weight `i`; `q` will be positive. -/
def amp (q : ℕ) (i : ℤ) : ℂ := (Real.sqrt (q ⊔ 1 : ℕ) : ℂ) ^ i

section
variable {q : ℕ}

private theorem root_ne (q : ℕ) : (Real.sqrt (q ⊔ 1 : ℕ) : ℂ) ≠ 0 := by
  have : 0 < q ⊔ 1 := by omega
  exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr this)).ne'

theorem amp_ne (q : ℕ) (i : ℤ) : amp q i ≠ 0 := zpow_ne_zero _ (root_ne _)

@[simp] theorem amp_zero (q : ℕ) : amp q 0 = 1 := zpow_zero _

theorem amp_add (q : ℕ) (i j : ℤ) : amp q (i+j) = amp q i * amp q j :=
  zpow_add₀ (root_ne _) _ _

theorem amp_neg (q : ℕ) (i : ℤ) : amp q (-i) = (amp q i)⁻¹ := zpow_neg _ _

theorem amp_def (hq : 0 < q) (i : ℤ) :
    amp q i = (Real.sqrt q : ℂ)^i := by
  rw [amp, sup_eq_left.mpr (show 1 ≤ q from hq)]

theorem amp_two (hq : 0 < q) : amp q 2 = q := by
  rw [amp_def hq]
  rw [zpow_ofNat]
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q : (0:ℝ) ≤ q)

theorem amp_twice (hq : 0 < q) (i : ℤ) : amp q (2*i) = (q : ℂ)^i := by
  rw [amp, zpow_mul, ← amp, amp_two hq]

theorem amp_sq (hq : 0 < q) (i : ℤ) : amp q i ^ 2 = (q : ℂ)^i := by
  rw [sq, ← amp_add, ← two_mul, amp_twice hq]

theorem amp_pow (hq : 0 < q) (m : ℕ) (i : ℤ) : amp (q^m) i = amp q i ^ m := by
  simp only [amp_def hq, amp_def (pow_pos hq m), Nat.cast_pow]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), Complex.ofReal_mul,
      mul_zpow, ih, pow_succ]

end

/-- Profile: place in degree `i` the spectral cycle of Frobenius
normalized by dividing by `amp q i`. -/
abbrev Profile := AddMonoidAlgebra (SpecCycle ℂ) ℤ

namespace Profile

variable {q : ℕ}

open AddMonoidAlgebra

/-- Coefficient, as additive map. -/
def pc (i : ℤ) : Profile →+ SpecCycle ℂ where
  toFun X := X.coeff i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem pc_ext {X Y : Profile} (h : ∀ i, pc i X = pc i Y) : X = Y := by
  apply coeff_injective
  exact Finsupp.ext h

theorem pc_mul (X Y : Profile) (i : ℤ) :
    pc i (X * Y) = ∑ j ∈ X.coeff.support, pc j X * pc (i-j) Y := by
  simpa only [sub_eq_neg_add] using! coeff_mul_apply_left X Y i

/-- Monomial. -/
def stamp (i : ℤ) (c : SpecCycle ℂ) : Profile := single i c

@[simp] theorem pc_stamp (i j : ℤ) (c : SpecCycle ℂ) :
    pc i (stamp j c) = if i = j then c else 0 := by
  simp only [eq_comm (a := i) (b := j)]
  exact Finsupp.single_apply (a := j) (a' := i) (b := c)

theorem pc_mul_stamp (X : Profile) (i j : ℤ) (c : SpecCycle ℂ) :
    pc i (X * stamp j c) = pc (i-j) X * c :=
  coeff_mul_single_apply X c j i

@[simp] theorem pc_one (i : ℤ) : pc i 1 = if i = 0 then 1 else 0 :=
  pc_stamp i 0 1

@[simp] theorem pc_natCast (n : ℕ) (i : ℤ) :
    pc i n = if i = 0 then (n : SpecCycle ℂ) else 0 :=
  pc_stamp i 0 n

theorem pc_natCast_mul (X : Profile) (n : ℕ) (i : ℤ) :
    pc i (n * X) = n * pc i X := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

@[simp] theorem stamp_mul (i j : ℤ) (a b : SpecCycle ℂ) :
    stamp i a * stamp j b = stamp (i+j) (a*b) :=
  single_mul_single i j a b

theorem coeff_summand_le {X Y : Profile} (hx : ∀ i, 0 ≤ pc i X)
    (hy : ∀ i, 0 ≤ pc i Y) (i j : ℤ) :
    pc i X * pc j Y ≤ pc (i+j) (X*Y) := by
  rw [pc_mul]
  have hn (k : ℤ) (_ : k ∈ X.coeff.support) :
      0 ≤ pc k X * pc (i+j-k) Y := mul_nonneg (hx _) (hy _)
  by_cases h : pc i X = 0
  · rw [h, zero_mul]
    exact Finset.sum_nonneg hn
  simpa using Finset.single_le_sum hn (Finsupp.mem_support_iff.mpr (show X.coeff i ≠ 0 from h))

theorem pc_mul_zero {X Y : Profile} {d e i : ℤ}
    (hx : ∀ j < d, pc j X = 0) (hy : ∀ j < e, pc j Y = 0) (hi : i < d+e) :
    pc i (X * Y) = 0 := by
  rw [pc_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j < d
  · rw [hx j h, zero_mul]
  rw [hy _ (by omega), mul_zero]

/-! ### Alternating total -/

section

/-- Euler weight in a given degree, including the sign. -/
def eWeight (q : ℕ) : Multiplicative ℤ →* SpecCycle ℂ where
  toFun i := ((i.toAdd.negOnePow : ℤ) : SpecCycle ℂ) * eAtom (amp q i.toAdd)
  map_one' := by simp
  map_mul' i j := by
    simp only [toAdd_mul, Int.negOnePow_add, Units.val_mul, Int.cast_mul,
      amp_add, map_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Euler cycle (alternating total after un-normalizing). -/
def euler (q : ℕ) : Profile →+* SpecCycle ℂ :=
  (lift _ _ _ (eWeight q)).toRingHom

theorem euler_stamp (q : ℕ) (i : ℤ) (c : SpecCycle ℂ) :
    euler q (stamp i c) = c * (i.negOnePow : ℤ) * eAtom (amp q i) := by
  rw [mul_assoc]
  exact lift_single (eWeight q) i c

theorem sum_stamp {X : Profile} (s : Finset ℤ) (h : ∀ i ∉ s, pc i X = 0) :
    ∑ i ∈ s, stamp i (pc i X) = X := by
  apply pc_ext
  intro j
  simp only [map_sum, pc_stamp, Finset.sum_ite_eq]
  split
  · rfl
  · exact (h _ ‹_›).symm

theorem euler_sum {X : Profile} (q : ℕ) (s : Finset ℤ) (h : ∀ i ∉ s, pc i X = 0) :
    euler q X = ∑ i ∈ s, (i.negOnePow : ℤ) • (eAtom (amp q i) * pc i X) := by
  conv => lhs; rw [← sum_stamp s h, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [euler_stamp, zsmul_eq_mul, mul_assoc, mul_comm (pc i X), mul_assoc]

theorem euler_nonneg {X : Profile}
    (he : ∀ i : ℤ, Even i → 0 ≤ pc i X)
    (ho : ∀ i : ℤ, Odd i → pc i X ≤ 0) :
    0 ≤ euler q X := by
  rw [euler_sum q X.coeff.support (fun i hi => Finsupp.notMem_support_iff.mp hi)]
  refine Finset.sum_nonneg fun i _ => ?_
  rcases Int.even_or_odd i with h|h
  · simp only [Int.negOnePow_even i h, Units.val_one, one_smul]
    exact mul_nonneg (eAtom_nonneg _) (he i h)
  · simp only [Int.negOnePow_odd i h, Units.val_neg, Units.val_one,
      neg_smul, one_smul, Left.nonneg_neg_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (eAtom_nonneg _) (ho i h)

/-- Trace of a power on Euler cycle: intended as point count. -/
def count (q m : ℕ) : Profile →+* ℂ := (moment m).comp (euler q)

theorem count_def (q m : ℕ) (X : Profile) :
    count q m X = moment m (euler q X) := rfl

end

/-! ### Palindromic symmetry -/

/-- Symmetry of normalized coefficients about `d`. -/
def IsPal (d : ℤ) (X : Profile) : Prop := ∀ i, pc (2*d-i) X = pc i X

section
variable {X Y : Profile} {d e : ℤ}

theorem isPal_of_low (h : ∀ i ≤ d, pc (2*d-i) X = pc i X) : IsPal d X := by
  intro i
  by_cases hi : i ≤ d
  · exact h i hi
  simpa only [sub_sub_cancel] using (h (2*d-i) (by omega)).symm

theorem IsPal.add (hx : IsPal d X) (hy : IsPal d Y) : IsPal d (X+Y) := by
  intro i; rw [map_add, hx i, hy i, map_add]

theorem IsPal.sub (hx : IsPal d X) (hy : IsPal d Y) : IsPal d (X-Y) := by
  intro i; rw [map_sub, hx i, hy i, map_sub]

theorem IsPal.natCast_mul (hx : IsPal d X) (n : ℕ) : IsPal d (n * X) := by
  intro i; rw [pc_natCast_mul, hx i, pc_natCast_mul]

theorem IsPal.mul (hx : IsPal d X) (hy : IsPal e Y) : IsPal (d+e) (X*Y) := by
  intro i
  rw [pc_mul, pc_mul]
  have mem (j) (hj : j ∈ X.coeff.support) : 2*d-j ∈ X.coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    change pc (2*d-j) X ≠ 0
    rw [hx j]
    exact Finsupp.mem_support_iff.mp hj
  refine Finset.sum_nbij' _ _ mem mem (fun _ _ => sub_sub_cancel _ _)
    (fun _ _ => sub_sub_cancel _ _) ?_
  intro j _
  rw [hx j, show 2*(d+e)-i-j = 2*e-(i-(2*d-j)) by omega, hy (i-(2*d-j))]

/-- Truncate high degrees and complete by reflection about `d`. -/
def mirror (d : ℤ) (X : Profile) : Profile :=
  ofCoeff (X.coeff.filter (· ≤ d) +
    (X.coeff.comapDomain (2*d - ·) (by intro _ _ _ _ h; dsimp at h; omega)).filter (d < ·))

theorem pc_mirror (d : ℤ) (X : Profile) (i : ℤ) :
    pc i (mirror d X) = if i ≤ d then pc i X else pc (2*d-i) X := by
  change (mirror d X).coeff i = if _ then X.coeff i else X.coeff (2*d-i)
  rw [mirror, coeff_ofCoeff, Finsupp.add_apply, Finsupp.filter_apply, Finsupp.filter_apply]
  by_cases h : i ≤ d
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h), add_zero, ite_eq_left h]
  rw [ite_eq_right h, ite_eq_left (lt_of_not_ge h), zero_add, ite_eq_right h]
  rfl

theorem isPal_mirror (d : ℤ) (X : Profile) : IsPal d (mirror d X) := by
  apply isPal_of_low
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · rw [show 2*i-i=i by omega]
  rw [pc_mirror, pc_mirror, ite_eq_left hi.le, ite_eq_right (by omega), sub_sub_cancel]

theorem IsPal.pure_mid (hx : IsPal d X) (h : ∀ i < d, pc i X = 0) :
    X = stamp d (pc d X) := by
  apply pc_ext
  intro i
  rw [pc_stamp]
  obtain hi|rfl|hi := lt_trichotomy i d
  · rw [ite_eq_right hi.ne, h _ hi]
  · rw [ite_eq_left rfl]
  rw [ite_eq_right hi.ne', ← hx i, h _ (by omega)]

theorem IsPal.euler_nonneg (hx : IsPal d X)
    (he : ∀ i ≤ d, Even i → 0 ≤ pc i X)
    (ho : ∀ i ≤ d, Odd i → pc i X ≤ 0) :
    0 ≤ euler q X := by
  apply Profile.euler_nonneg
  · intro i hi
    by_cases h : i ≤ d
    · exact he _ h hi
    rw [← hx i]
    exact he _ (by omega) ((even_two_mul _).sub hi)
  · intro i hi
    by_cases h : i ≤ d
    · exact ho _ h hi
    rw [← hx i]
    exact ho _ (by omega) ((even_two_mul _).sub_odd hi)

end

/-! ### Projective space -/

def IsProj (d : ℤ) (X : Profile) : Prop :=
  ∀ i : ℤ, pc i X = if Even i ∧ 0 ≤ i ∧ i ≤ 2*d then 1 else 0

theorem IsProj.unique {X Y : Profile} {d : ℤ} (hx : IsProj d X) (hy : IsProj d Y) :
    X = Y :=
  pc_ext (fun i => (hx i).trans (hy i).symm)

theorem IsProj.isPal {X : Profile} {d : ℤ} (hx : IsProj d X) : IsPal d X := by
  intro i
  rw [hx, hx]
  exact if_congr (by simp only [Int.even_iff]; omega) rfl rfl

/-- Profile of a projective line. -/
def lineClass : Profile := 1 + stamp 2 1

theorem isProj_lineClass : IsProj 1 lineClass := by
  intro i
  rw [lineClass, map_add, pc_one, pc_stamp]
  simp only [Int.even_iff]
  split_ifs <;> first | omega | simp

theorem isPal_lineClass : IsPal 1 lineClass := isProj_lineClass.isPal

theorem pc_line_mul (i : ℤ) (X : Profile) :
    pc i (lineClass * X) = pc i X + pc (i-2) X := by
  rw [mul_comm, lineClass, mul_add, mul_one, map_add, pc_mul_stamp, mul_one]

theorem euler_line (hq : 0 < q) : euler q lineClass = 1 + eAtom (q : ℂ) := by
  rw [lineClass, map_add, map_one, euler_stamp, amp_two hq]
  simp

theorem count_line (hq : 0 < q) (m : ℕ) : count q m lineClass = 1 + (q : ℂ)^m := by
  rw [count_def, euler_line hq, map_add, map_one, moment_eAtom]

/-! ### Hard Lefschetz and primitives -/

def prim (i : ℤ) (X : Profile) : SpecCycle ℂ := pc i X - pc (i-2) X

/-- Profile consequences of hard Lefschetz with a Frobenius-compatible class. -/
structure HL (d : ℤ) (X : Profile) : Prop where
  nonneg : ∀ i, 0 ≤ pc i X
  pal : IsPal d X
  prim_nonneg : ∀ i ≤ d, 0 ≤ prim i X

theorem HL.exists_prim {d : ℤ} {X : Profile} (hx : HL d X) {a : ℂ} {i : ℤ}
    (ha : eAtom a ≤ pc i X) : ∃ j ≤ d, eAtom a ≤ prim j X := by
  classical
  let s := X.coeff.support.filter fun j => (pc j X).coeff a ≠ 0
  have mem (j : ℤ) : j ∈ s ↔ (pc j X).coeff a ≠ 0 := by
    refine Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finsupp.mem_support_iff.mpr ?_, h⟩⟩
    intro (he : pc j X = 0)
    exact h (he.symm ▸ rfl)
  have hs : s.Nonempty := ⟨i, (mem i).mpr ((eAtom_le (hx.nonneg _)).mp ha)⟩
  let j := s.min' hs
  have hj := (mem j).mp (s.min'_mem hs)
  have hj' : j ≤ d := by
    have : j ≤ 2*d-j := s.min'_le _ ((mem _).mpr (by rwa [hx.pal]))
    omega
  refine ⟨j, hj', (eAtom_le (hx.prim_nonneg j hj')).mpr ?_⟩
  have hz : (pc (j-2) X).coeff a = 0 := by
    by_contra h
    have : j ≤ j-2 := s.min'_le _ ((mem _).mpr h)
    omega
  rw [prim, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, hz, sub_zero]
  exact hj

/-- Move a primitive towards the middle by multiplying by a projective line. -/
theorem HL.prim_le {d : ℤ} {X : Profile} (hx : HL d X) {i : ℤ} (hi : i < d) :
    prim i X ≤ prim (i+2) (lineClass * X) := by
  have hp : pc i X ≤ pc (i+2) X := by
    by_cases h : i+2 ≤ d
    · have := hx.prim_nonneg _ h
      rwa [prim, add_sub_cancel_right, sub_nonneg] at this
    rw [show i+2 = 2*d-i by omega, hx.pal]
  unfold prim
  rw [add_sub_cancel_right, pc_line_mul, pc_line_mul, add_sub_cancel_right,
    add_comm (pc i X), add_sub_add_right_eq_sub]
  exact sub_le_sub_right hp _

structure HLFamily (Good : ℕ → Profile → Prop) : Prop where
  line : Good 1 lineClass
  mul : ∀ ⦃d e X Y⦄, Good d X → Good e Y → Good (d+e) (X*Y)
  hl : ∀ ⦃d : ℕ⦄ ⦃X⦄, Good d X → HL d X

namespace HLFamily

variable {Good : ℕ → Profile → Prop} (h : HLFamily Good) {d : ℕ} {X : Profile} {a : ℂ}
include h

theorem exists_high_dim (hx : Good d X) {i : ℤ} (ha : eAtom a ≤ pc i X) (n : ℕ) :
    ∃ e ≥ n, ∃ Y, Good e Y ∧ eAtom a ≤ pc i Y := by
  induction n with
  | zero => exact ⟨d, d.zero_le, X, hx, ha⟩
  | succ n ih =>
    obtain ⟨e, he, Y, hy, hb⟩ := ih
    refine ⟨1+e, by omega, _, h.mul h.line hy, hb.trans ?_⟩
    rw [pc_line_mul]
    exact le_add_of_nonneg_right ((h.hl hy).nonneg _)

theorem exists_middle (hx : Good d X) {i : ℤ} (ha : eAtom a ≤ pc i X) (n : ℕ) :
    ∃ e ≥ n, ∃ Y, Good e Y ∧ eAtom a ≤ prim e Y := by
  obtain ⟨d, hd, X, hx, ha⟩ := h.exists_high_dim hx ha n
  obtain ⟨j, hj, hj'⟩ := (h.hl hx).exists_prim ha
  clear ha
  obtain ⟨k,hk⟩ : ∃ k : ℕ, (d:ℤ) = j+k := ⟨((d:ℤ)-j).toNat, by omega⟩
  induction k generalizing j d X with
  | zero =>
    have : j = d := by omega
    exact ⟨d,hd,X,hx,this ▸ hj'⟩
  | succ k ih =>
    exact ih (j := j+2) (d := 1+d) (by omega) _ (h.mul h.line hx) (by omega)
      (hj'.trans ((h.hl hx).prim_le (by omega))) (by omega)

theorem exists_pow (hx : Good d X) {i : ℤ} (ha : eAtom a ≤ pc i X) (k : ℕ) :
    ∃ e Y j, Good e Y ∧ eAtom (a^k) ≤ pc j Y := by
  induction k with
  | zero => exact ⟨1, lineClass, 0, h.line, by simp [lineClass]⟩
  | succ k ih =>
    obtain ⟨e,Y,j,hy,hb⟩ := ih
    refine ⟨e+d, Y*X, j+i, h.mul hy hx, ?_⟩
    rw [pow_succ, map_mul]
    exact (mul_le_mul hb ha (eAtom_nonneg _) ((h.hl hy).nonneg _)).trans
      (coeff_summand_le (h.hl hy).nonneg (h.hl hx).nonneg j i)

/-- Amplification: a uniform bound on normalized eigenvalues in primitive
middles, even just in high dimension, implies the unit bound everywhere. -/
theorem amplify (σ : ℂ ≃ₐ[ℚ] ℂ) (C : ℝ) (n : ℕ)
    (hmid : ∀ (e : ℕ), n ≤ e → ∀ Y, Good e Y →
      ∀ b, eAtom b ≤ prim e Y → ‖σ b‖ ≤ C)
    (hx : Good d X) {i : ℤ} (ha : eAtom a ≤ pc i X) :
    ‖σ a‖ ≤ 1 := by
  by_contra! hgt
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt C hgt
  obtain ⟨_,_,_,hy,hb⟩ := h.exists_pow hx ha k
  obtain ⟨e,he,Y,hy',hb'⟩ := h.exists_middle hy hb n
  exact hk.not_ge (by simpa only [map_pow, Complex.norm_pow] using hmid e he Y hy' _ hb')

end HLFamily

/-! ### Pencil algebra -/

/-- Virtual profile from the two arms of the union, subtracting the ambient. -/
def arms (X Y : Profile) : Profile := Y * X + Y * X - X * lineClass * X

/-- Profile conditions obtained from the pencil.
Here (d) is the dimension, (n) the number of nodes. -/
structure PencilInput (q d n : ℕ) (X Y W Q Pz : Profile) : Prop where
  hl : HL d X
  yPal : IsPal d Y
  wPal : IsPal (2*(d:ℤ)-1) W
  qPal : IsPal (2*(d:ℤ)-2) Q
  proj : IsProj (2*(d:ℤ)-1) Pz
  quadWL : ∀ i < 2*(d:ℤ)-2, pc i Q = pc i Pz
  yWL : ∀ i < (d:ℤ), pc i (X * lineClass) = pc i Y
  yMid : pc d (X * lineClass) ≤ pc d Y
  lower : ∀ i ≤ 2*(d:ℤ)-1, pc i (arms X Y) ≤ pc i (W+n)
  upper : ∀ i < 2*(d:ℤ)-1, pc i (W+n) - pc i (arms X Y) ≤ pc i (n*Q)
  variance : ∀ m > 0, ∃ a : ℕ,
    count q m (lineClass * (W - n*(Q-1)) - Y^2) = a
  quadCount : ∀ m > 0, (q : ℂ)^m * count q m Q - count q m Pz + 1 = ((q : ℂ)^m)^d

namespace PencilInput

variable {d n : ℕ} {X Y W Q Pz : Profile} (H : PencilInput q d n X Y W Q Pz)
local notation "A" => mirror ((d:ℤ)-1) X
local notation "z" => (2*(d:ℤ)-1)
local notation "P" => lineClass

private theorem pcA {i : ℤ} (hi : i < d) :
    pc i A = pc i X := by
  rw [pc_mirror, ite_eq_left (by omega)]

include H

private theorem diffY (i : ℤ) (hi : i < d) :
    pc i (Y - P*A) = 0 := by
  rw [map_sub, ← H.yWL i hi, mul_comm X, pc_line_mul, pc_line_mul, pcA hi, pcA (by omega),
    sub_self]

/-- The middle discrepancy. -/
private theorem v_mid :
    ∃ V : SpecCycle ℂ, prim d X ≤ V ∧ Y - P*A = stamp d V := by
  have pal : IsPal d (Y - P*A) := by
    apply H.yPal.sub
    simpa only [show 1+((d:ℤ)-1) = d by omega] using
      isPal_lineClass.mul (isPal_mirror ((d:ℤ)-1) X)
  refine ⟨_, ?_, pal.pure_mid H.diffY⟩
  rw [prim, map_sub, pc_line_mul]
  have h : pc d A = pc ((d:ℤ)-2) X := by
    rw [pc_mirror, ite_eq_right (by omega)]
    congr 2
    omega
  rw [h, pcA (by omega), ← sub_sub]
  exact sub_le_sub_right (le_sub_iff_add_le.mpr (by
    simpa only [mul_comm X, pc_line_mul] using H.yMid)) _

private theorem pc_arms (i : ℤ) (hi : i ≤ z) :
    pc i (arms A Y) = pc i (arms X Y) := by
  have hd (j : ℤ) (hj : j < d) : pc j (A-X) = 0 := by
    rw [map_sub, pcA hj, sub_self]
  have hy (j : ℤ) (hj : j < d) : pc j (Y - X*P) = 0 := by
    rw [map_sub, H.yWL j hj, sub_self]
  have e : arms A Y - arms X Y = (Y - P*A)*(A-X)+(Y-X*P)*(A-X) := by
    unfold arms
    ring
  rw [← sub_eq_zero, ← map_sub, e, map_add, pc_mul_zero H.diffY hd (by omega),
    pc_mul_zero hy hd (by omega), add_zero]

private theorem pal_arms : IsPal z (arms A Y) := by
  let hp := isPal_mirror ((d:ℤ)-1) X
  have hl : IsPal z (Y*A) := by
    rw [show z = (d:ℤ)+(d-1) by omega]
    exact H.yPal.mul hp
  refine (hl.add hl).sub ?_
  rw [show z = ((d:ℤ)-1)+1+((d:ℤ)-1) by omega]
  exact (hp.mul isPal_lineClass).mul hp

private theorem qOdd {i : ℤ} (hi : Odd i) : pc i Q = 0 := by
  have low j (hj : Odd j) (h : j < 2*(d:ℤ)-2) : pc j Q = 0 := by
    rw [H.quadWL j h, H.proj j, ite_eq_right (fun he => (Int.not_even_iff_odd.mpr hj) he.1)]
  by_cases h : i < 2*(d:ℤ)-2
  · exact low i hi h
  rw [← H.qPal i]
  exact low _ ((even_two_mul _).sub_odd hi) (by rw [Int.odd_iff] at hi; omega)

private theorem qLow {i : ℤ} (hi : i ≤ z) :
    pc i (P*Q - Pz + 1) = pc i Q := by
  rw [map_add, map_sub, pc_line_mul, pc_one, H.quadWL (i-2) (by omega),
    H.proj (i-2), H.proj i]
  simp only [Int.even_iff]
  split_ifs <;> first | omega | simp

local notation "R" => ((n : Profile)*(P*Q - Pz) - (W - arms A Y))

private theorem pc_R (i : ℤ) (hi : i ≤ z) :
    pc i R = pc i (n*Q) - (pc i (W+n) - pc i (arms X Y)) := by
  rw [show R = n*(P*Q-Pz+1) - (W+n - arms A Y) by ring]
  rw [map_sub, pc_natCast_mul, H.qLow hi, map_sub, H.pc_arms i hi,
    pc_natCast_mul]

private theorem R_nonneg : 0 ≤ euler q R := by
  have hp : IsPal z (P*Q) := by
    rw [show z = 1 + (2*(d:ℤ)-2) by omega]
    exact isPal_lineClass.mul H.qPal
  have hr : IsPal z R :=
    ((hp.sub H.proj.isPal).natCast_mul n).sub (H.wPal.sub H.pal_arms)
  apply hr.euler_nonneg
  · intro i hi he
    rw [H.pc_R i hi]
    exact sub_nonneg.mpr (H.upper i (by rw [Int.even_iff] at he; omega))
  · intro i hi ho
    rw [H.pc_R i hi, pc_natCast_mul, H.qOdd ho, mul_zero]
    exact sub_nonpos.mpr (sub_nonneg.mpr (H.lower i hi))

/-- Variance rearranged as an effective spectral cycle estimate.

The cycle contains `[a² qᵈ]` for each primitive middle eigenvalue `a`.
Its moments are bounded above by a constant times `q^((d+1)m)`,
hence all points in it have norm at most `q^(d+1)`.
-/
theorem moment_certificate (hq : 0 < q) (a : ℂ) (ha : eAtom a ≤ prim d X) :
    ∃ S : SpecCycle ℂ, eAtom (a^2 * q^d) ≤ S ∧
      ∀ m > 0, ∃ e : ℕ, moment m S + e = (1+(q:ℂ)^m)*(n*((q:ℂ)^m)^d) := by
  refine ⟨euler q (P*R + (Y - P*A)^2), ?_, ?_⟩
  · obtain ⟨V,hV,he⟩ := H.v_mid
    rw [map_add, map_mul (euler q), he]
    refine le_add_of_nonneg_of_le (mul_nonneg ?_ H.R_nonneg) ?_
    · rw [euler_line hq]
      exact add_nonneg zero_le_one (eAtom_nonneg _)
    · rw [sq (stamp ..), stamp_mul, ← two_mul, euler_stamp, amp_twice hq, zpow_natCast,
        Int.negOnePow_even _ (even_two_mul _), Units.val_one, Int.cast_one, mul_one,
        sq, map_mul, map_mul]
      have hv := ha.trans hV
      refine mul_le_mul_of_nonneg_right ?_ (eAtom_nonneg _)
      exact mul_le_mul hv hv (eAtom_nonneg _) ((eAtom_nonneg _).trans hv)
  · intro m hm
    obtain ⟨e,he⟩ := H.variance m hm
    refine ⟨e,?_⟩
    have hr : P*R + (Y-P*A)^2 + (P*(W-n*(Q-1))-Y^2) =
        P*(n*((P-1)*Q-Pz+1)) := by
      unfold arms
      ring
    rw [← count_def, ← he, ← map_add, hr, map_mul, map_mul, map_natCast, map_add,
      map_sub, map_mul, map_sub, map_one, count_line hq, add_sub_cancel_left,
      H.quadCount m hm]

end PencilInput
end Profile
end OAI.NumberTheory.Transcendence.Deep.Weil
