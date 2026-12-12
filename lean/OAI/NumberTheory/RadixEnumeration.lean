module

public import OAI.NumberTheory.ModulusFactorization
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Radix enumeration with subgroup blocks

Enumerate modular tuples by additive coordinate contributions whose carries take few
values. The same enumeration identifies initial intervals with scalar annihilator
subgroups.
-/

public noncomputable section
namespace OAI.NumberTheory


structure RadixEnumeration (n : ℕ) (D : Type) [Fintype D] where
  fee : D → ZMod n → ℕ
  zero_fee (d) : fee d 0 = 0
  price : (D → ZMod n) → ℕ
  price_eq (x) : price x = ∑ d, fee d (x d)
  bij : Set.BijOn price Set.univ (Set.Iio (n ^ Fintype.card D))

namespace RadixEnumeration

variable {n : ℕ} {D : Type} [Fintype D] (t : RadixEnumeration n D)

@[expose] def Block (s : ℕ) : Prop :=
  s ≤ n ^ Fintype.card D ∧ ∃ r : ℕ, ∀ x, t.price x < s ↔ r • x = 0

lemma injective : Function.Injective t.price := Set.injOn_univ.mp t.bij.injOn

lemma lt (x) : t.price x < n ^ Fintype.card D := t.bij.mapsTo (Set.mem_univ x)

lemma price_zero : t.price 0 = 0 := by rw [t.price_eq]; simp [t.zero_fee]

lemma block_one : t.Block 1 :=
  ⟨(Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (t.lt 0))),
    1, fun x ↦ by rw [one_smul, Nat.lt_one_iff, ← t.injective.eq_iff (a := x), t.price_zero]⟩

/-- Carry complexity. -/
@[expose] def Light (M : ℕ) : Prop :=
  ∃ c : Finset ℤ, c.card ≤ M ∧
    ∀ x y, (t.price (x+y) : ℤ) - (t.price x + (t.price y : ℤ)) ∈ c

/-- Tiling overhead. -/
@[expose] def Tiles (A : ℕ) : Prop :=
  ∀ N : ℕ, ∃ p ≤ N / (n ^ Fintype.card D) + A,
    ∃ s : Fin p → ℕ, ∑ j, s j = N ∧ ∀ j, t.Block (s j)

section TensorBound

variable [NeZero n] (f : ModulusFactorization n)

/-! Peel a high digit. -/

private def digit (x : ZMod n) : Fin f.b :=
  ⟨(rescaleZMod f.b x).val, ZMod.val_lt _⟩

private def weave (x : D → ZMod n) : Fin (f.b ^ Fintype.card D) :=
  finFunctionFinEquiv (fun j ↦ digit f (x ((Fintype.equivFin D).symm j)))

private def weight (j : D) : ℕ :=
  f.b ^ (Fintype.equivFin D j).val

private lemma weave_eq (x : D → ZMod n) :
    (weave f x).val = ∑ j, (digit f (x j)).val * weight f j := by
  rw [weave, finFunctionFinEquiv_apply, ← Equiv.sum_comp (Fintype.equivFin D)]
  simp only [Equiv.symm_apply_apply, weight]

private def rest (x : D → ZMod n) : D → ZMod f.a :=
  fun j ↦ f.residue (x j)

private lemma onto (d : Fin (f.b ^ Fintype.card D)) (y : D → ZMod f.a) :
    ∃ x, weave f x = d ∧ rest f x = y := by
  obtain ⟨z, rfl⟩ := finFunctionFinEquiv.surjective d
  refine ⟨fun j ↦ f.combine (z (Fintype.equivFin D j)).val (y j), ?_,
    funext fun j ↦ f.residue_combine ..⟩
  rw [weave]
  congr 1
  funext i
  rw [Equiv.apply_symm_apply]
  ext
  simp [digit, ModulusFactorization.high_combine, ZMod.val_natCast, Nat.mod_eq_of_lt]

private def carries : Finset ℤ := {0, 1, -(f.b : ℤ), 1 - (f.b : ℤ)}

private lemma digit_carry (x y : ZMod n) :
    ((digit f (x+y)).val : ℤ) - ((digit f x).val + ((digit f y).val : ℤ)) ∈ carries f := by
  obtain ⟨c, hc, h⟩ := rescaleZMod_carry f.b x y
  rw [Finset.mem_Icc] at hc
  let e := ((digit f (x+y)).val : ℤ) - ((digit f x).val + ((digit f y).val : ℤ))
  have dvd : (f.b : ℤ) ∣ e - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [e, digit, h]
  obtain ⟨r, hr⟩ := dvd
  have ge : -2 < r := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg f.b)
    unfold e at hr
    omega
  have le : r < 1 := by
    by_contra! h'
    have := mul_le_mul_of_nonneg_left h' (Int.natCast_nonneg f.b)
    unfold e at hr
    omega
  change e ∈ carries f
  simp only [carries, Finset.mem_insert, Finset.mem_singleton]
  interval_cases r <;> omega

variable (u : RadixEnumeration f.a D)

private abbrev q (D : Type) [Fintype D] := f.b ^ Fintype.card D

private def join (x : D → ZMod n) : ℕ :=
  (weave f x).val + q f D * u.price (rest f x)

private lemma join_lt (x : D → ZMod n) (s : ℕ) :
    join f u x < q f D * s ↔ u.price (rest f x) < s := by
  rw [join, mul_comm _ s, ← Nat.div_lt_iff_lt_mul (NeZero.pos (q f D)),
    Nat.add_mul_div_left _ _ (NeZero.pos _), Nat.div_eq_of_lt (weave f x).isLt, zero_add]

omit [NeZero n] in
private lemma total (D : Type) [Fintype D] :
    q f D * f.a ^ Fintype.card D = n ^ Fintype.card D := by
  rw [q, ← mul_pow, mul_comm, f.eq]

private lemma bij_join :
    Set.BijOn (join f u) Set.univ (Set.Iio (n ^ Fintype.card D)) := by
  have lt (x) : join f u x < n ^ Fintype.card D :=
    (total f D) ▸ ((join_lt f u x _).mpr (u.lt _))
  have sur : Set.SurjOn (join f u) Set.univ (Set.Iio (n ^ Fintype.card D)) := by
    intro i hi
    have h : i / q f D < f.a ^ Fintype.card D := by
      rw [Nat.div_lt_iff_lt_mul (NeZero.pos _), mul_comm, total]
      exact hi
    obtain ⟨y, -, hy⟩ := u.bij.surjOn h
    obtain ⟨x, hx, rfl⟩ := onto f ⟨i % q f D, Nat.mod_lt _ (NeZero.pos _)⟩ y
    exact ⟨x, Set.mem_univ _, by rw [join, hx, hy]; exact Nat.mod_add_div ..⟩
  let g (x) : Fin (n ^ Fintype.card D) := ⟨_, lt x⟩
  have bg : Function.Bijective g := by
    classical
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun i ↦ ?_, by simp [ZMod.card]⟩
    obtain ⟨x, -, hx⟩ := sur i.isLt
    exact ⟨x, Fin.ext hx⟩
  exact ⟨fun x _ ↦ lt x, fun _ _ _ _ h ↦ bg.1 (Fin.ext h), sur⟩

private def extend : RadixEnumeration n D where
  price := join f u
  bij := bij_join f u
  fee j x := (digit f x).val * weight f j + q f D * u.fee j (f.residue x)
  zero_fee j := by simp [digit, u.zero_fee]
  price_eq x := by
    rw [join, weave_eq, u.price_eq, Finset.mul_sum, Finset.sum_add_distrib]
    rfl

private lemma light {M} (h : u.Light M) : (extend f u).Light (4 ^ Fintype.card D * M) := by
  classical
  obtain ⟨c, hc, hh⟩ := h
  let p := Fintype.piFinset (fun _ : D ↦ carries f)
  have h4 : (carries f).card ≤ 4 := by
    unfold carries
    refine (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le ..).trans (Nat.succ_le_succ ?_)
    exact Finset.card_le_two
  have hp : p.card ≤ 4 ^ Fintype.card D := by
    simpa [p] using Nat.pow_le_pow_left h4 (Fintype.card D)
  let val (v : D → ℤ) : ℤ := ∑ j, v j * weight f j
  refine ⟨(p ×ˢ c).image (fun z ↦ val z.1 + q f D * z.2), ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul hp hc
  intro x y
  let v (j : D) : ℤ :=
    ((digit f ((x+y) j)).val : ℤ) - ((digit f (x j)).val + ((digit f (y j)).val : ℤ))
  have hv : v ∈ p := Fintype.mem_piFinset.mpr (fun j ↦ digit_carry ..)
  have vv : val v = ((weave f (x+y)).val : ℤ) -
      ((weave f x).val + ((weave f y).val : ℤ)) := by
    simp only [val, v, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      weave_eq, Nat.cast_sum, Nat.cast_mul]
  refine Finset.mem_image.mpr ⟨(v, _), Finset.mem_product.mpr
    ⟨hv, hh (rest f x) (rest f y)⟩, ?_⟩
  have r : rest f (x+y) = rest f x + rest f y := funext fun _ ↦ map_add ..
  simp only [vv, extend, join, r, Nat.cast_add, Nat.cast_mul]
  ring

private lemma block {s} (h : u.Block s) : (extend f u).Block (q f D * s) := by
  obtain ⟨hs, r, hr⟩ := h
  refine ⟨(Nat.mul_le_mul_left _ hs).trans (total f D).le, f.b * r, fun x ↦ ?_⟩
  have rr : r • rest f x = rest f (r • x) := funext fun _ ↦ (map_nsmul ..).symm
  rw [show (extend f u).price x = join f u x from rfl, join_lt, hr, rr, mul_smul]
  generalize (r • x) = y
  rw [funext_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  change f.residue (y j) = 0 ↔ f.b • y j = 0
  rw [← f.injective_up.eq_iff, rescaleZMod_zero, f.up_residue, nsmul_eq_mul]

private lemma tiles {A B} (h : u.Tiles A) (le : A + q f D ≤ B) : (extend f u).Tiles B := by
  intro N
  obtain ⟨p, hp, s, sum, hs⟩ := h (N / q f D)
  refine ⟨p + N % q f D, ?_, Fin.append (fun j ↦ q f D * s j) (fun _ ↦ 1), ?_, ?_⟩
  · rw [Nat.div_div_eq_div_mul, total] at hp
    have := Nat.mod_lt N (NeZero.pos (q f D))
    omega
  · rw [Fin.sum_univ_add]
    simp [← Finset.mul_sum, sum, Nat.div_add_mod]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using block f u (hs j)
    · intro j; simpa using (extend f u).block_one

end TensorBound

variable (D)

private theorem root : ∃ t : RadixEnumeration 1 D, t.Light 1 ∧ t.Tiles 0 := by
  let t : RadixEnumeration 1 D :=
    { fee := 0
      zero_fee := fun _ ↦ rfl
      price := 0
      price_eq := fun _ ↦ by simp
      bij := by
        refine ⟨fun _ _ ↦ by simp, fun _ _ _ _ _ ↦ Subsingleton.elim .., ?_⟩
        intro j hj
        have : j = 0 := by simpa using hj
        subst j
        exact ⟨0, Set.mem_univ _, rfl⟩ }
  exact ⟨t, ⟨{0}, by simp, fun _ _ ↦ by simp [t]⟩,
    fun N ↦ ⟨N, by simp, fun _ ↦ 1, by simp, fun _ ↦ t.block_one⟩⟩

/-- With k chunks, each at most h places. -/
theorem plan (L h k r : ℕ) [NeZero L] (le : r ≤ k*h) :
    ∃ t : RadixEnumeration (L ^ r) D,
      t.Light ((4 ^ Fintype.card D) ^ k) ∧ t.Tiles (k * (L ^ Fintype.card D) ^ h) := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := by simpa using le
    rw [this, pow_zero, pow_zero, zero_mul]
    exact root D
  | succ k ih =>
    let f : ModulusFactorization (L ^ r) :=
      ⟨L ^ (r-h), L ^ min r h, by rw [← pow_add]; congr 1; omega⟩
    rw [Nat.succ_mul] at le
    obtain ⟨u, hu, ht⟩ := ih (r-h) (by omega)
    rw [pow_succ', Nat.succ_mul]
    refine ⟨extend f u, light f u hu, tiles f u ht (add_le_add le_rfl ?_)⟩
    change (L ^ min r h) ^ Fintype.card D ≤ _
    rw [pow_right_comm]
    exact Nat.pow_le_pow_right (NeZero.pos _) (min_le_right _ _)

end RadixEnumeration
end OAI.NumberTheory
