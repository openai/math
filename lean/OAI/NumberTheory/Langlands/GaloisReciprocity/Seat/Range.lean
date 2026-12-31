module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Tight.Concat
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.OccOps
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.Tactic.LinearCombination

/-!
# Range bound

If the age-times-rate on the opposite slot lies in [L,U], the length
k lies between L and U times read mass. This is an asymptotic consequence
of the two inequalities.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open Langlands

open Langlands.ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K} {p : Nat.Primes}
variable {P : S.Peeler} {C : R.Bundle} {e : S.P.Eval p}
variable {F G : Profile K.G} {j : ℤ}

private lemma Twin.nsmul_right (tw : Twin K p j F G) (n : ℕ) :
    Twin K p j F (n • G) := by
  obtain ⟨j,x,y,l,f,g⟩ := tw
  refine ⟨j,x,y,l,f,?_⟩
  change ∀ᵐ z ∂K.κ, G z ≠ 0 → _ at g
  refine g.mono fun z hz nz => hz ?_
  exact fun k => nz (by simp [k])

private lemma asymptotic (c : ℝ) {x y : ℝ} (bd : ∀ n : ℕ, n * (x-y) ≤ c) : x ≤ y := by
  by_contra! gt
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(x-y))
  exact ((div_lt_iff₀ (by linarith)).mp hn).not_ge (bd n)

private lemma cap (p : Nat.Primes) (j : ℤ) (F : Profile K.G) :
    ∃ d, 0 ≤ d ∧ ∀ z, rate p j z.1.toAdd * F z ≤ d := by
  obtain ⟨d,h⟩ := (signal_rate p j F).bdd
  exact ⟨max d 0, le_max_right .., fun z =>
    ((le_abs_self _).trans (h z)).trans (le_max_left ..)⟩

@[expose] noncomputable def density (S : Seat R K) (p : Nat.Primes) (j : ℤ)
    (e : S.P.Eval p) (G : Profile K.G) (z : K.Z) : ℝ :=
  rate p j z.1.toAdd * G (S.hop p j e z)

lemma density_measurable : Measurable (S.density p j e G) :=
  ((continuous_rate p j).comp continuous_fst.toAdd).measurable.mul
    (G.measurable.comp (S.continuous_hop p j e).measurable)

lemma density_range (G : Profile K.G) :
    ∃ d, 0 ≤ d ∧ ∀ z, S.density p j e G z ∈ Set.Icc 0 d := by
  obtain ⟨d,h,f⟩ := cap p (-j) G
  refine ⟨d,h,fun z => ⟨mul_nonneg (rate_pos ..).le (G.nonneg _), ?_⟩⟩
  have k := f (S.hop p j e z)
  rwa [hop_time, rate_flip] at k

namespace Tight

variable (t : Tight P e C) {a b : ℝ}

private lemma k_zero (a b : ℝ) : t.k 0 a b = 0 := by
  obtain ⟨w,h⟩ := exists_gt (t.F.mass + (0 : Profile K.G).mass)
  have n : 0 ≤ w := (add_nonneg t.F.mass_nonneg (Profile.mass_nonneg _)).trans h.le
  rw [← t.k_eq h, aper, t.h.slot_bot C n, t.h.station_rehearsal.sp_bot,
    inf_bot_eq, e.elength_bot]

private lemma k_nsmul (n : ℕ) :
    t.k (n • G) a b ≤ n * t.k G a b := by
  induction n with
  | zero => simp [k_zero]
  | succ n ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (t.subadd ..).trans (add_le_add ih le_rfl)

variable [Arith.EvalRank] {L U : ℝ}

private lemma stack (tw : Twin K p j t.F G)
    {c : ℝ} (i : a ≤ b) (j' : b ≤ c)
    (n : ℕ) (tall : S.Tall p j e t.F (n • G) (c-b)) :
    n * t.k G a b ≤ t.k (n • G) b c := by
  induction n with
  | zero => simpa using t.k_nonneg 0 b c
  | succ n ih =>
    refine le_trans ?_ (t.k_full (tw.nsmul_right _) tall a)
    rw [succ_nsmul', Nat.cast_succ, add_comm (n:ℝ), add_mul, one_mul]
    refine le_trans (add_le_add le_rfl (ih (tall.mono .rfl ?_ le_rfl))) (t.concat i j' ..)
    rw [succ_nsmul]
    exact .of_forall fun z => le_add_of_nonneg_right (G.nonneg z)

private lemma lo (tw : Twin K p j t.F G) (tall : S.Tall p j e t.F G (b-a))
    (h : ∀ᵐ z ∂K.κ, t.F z ≠ 0 → L ≤ S.density p j e G z) :
    L * t.r ≤ t.k G a b := by
  obtain ⟨d,_,f⟩ := cap p j t.F
  refine asymptotic (d * t.r) fun n => ?_
  let x := b - (n * L - d)
  have cr : S.Cross p j e t.F (n • G) (b-x) := by
    refine h.mono fun z hz k => ?_
    rw [Profile.nsmul_apply, nsmul_eq_mul]
    unfold density at hz
    unfold x
    linear_combination (n:ℝ) * (hz k) + f z
  have m := (t.k_cross (tw.nsmul_right n) cr).trans (t.k_nsmul n)
  have i := m.trans (mul_le_mul_of_nonneg_left (t.k_full tw tall x) (Nat.cast_nonneg _))
  have q : (n * L - d) * t.r ≤ n * t.k G a b := by
    rw [show n * L - d = b - x by simp [x]]
    exact (mul_le_mul_of_nonneg_right (le_max_left ..) t.r_nonneg).trans i
  linear_combination q

private lemma hi (tw : Twin K p j t.F G) (u : 0 ≤ U)
    (h : ∀ᵐ z ∂K.κ, t.F z ≠ 0 → S.density p j e G z ≤ U) :
    t.k G a b ≤ U * t.r := by
  rcases le_total b a with i|i
  · refine (t.k_le ..).trans (mul_le_mul_of_nonneg_right ?_ t.r_nonneg)
    exact max_le ((sub_nonpos.mpr i).trans u) u
  obtain ⟨d,hd,f⟩ := cap p j t.F
  refine asymptotic (d * t.r) fun n => ?_
  let c := b + (n * U + d)
  have j' : b ≤ c := le_add_of_nonneg_right (by positivity)
  have tall : S.Tall p j e t.F (n • G) (c-b) := by
    refine h.mono fun z hz k _ => ?_
    rw [Profile.nsmul_apply, nsmul_eq_mul]
    unfold density at hz
    unfold c
    linear_combination f z + (n:ℝ) * (hz k)
  have m := (t.stack tw i j' n tall).trans (t.k_le ..)
  rw [Arith.width, max_eq_left (sub_nonneg.mpr j')] at m
  unfold c at m
  linear_combination m

lemma error_bound (tw : Twin K p j t.F G) (tall : S.Tall p j e t.F G (b-a)) (u : 0 ≤ U)
    (h : ∀ᵐ z ∂K.κ, t.F z ≠ 0 → S.density p j e G z ∈ Set.Icc L U) :
    |t.k G a b - S.contact p j e t.occ G| ≤ (U-L) * t.r := by
  have lo := t.lo tw tall (h.mono fun _ m k => (m k).1)
  have hi := t.hi (a:=a) (b:=b) tw u (h.mono fun _ m k => (m k).2)
  have g : ∀ᵐ z ∂K.κ, rate p j z.1.toAdd * t.occ z * G (S.hop p j e z) ∈
      Set.Icc (L * t.occ z) (U * t.occ z) := by
    have s : ∀ᵐ z ∂K.κ, t.F z = 0 → t.occ z = 0 := t.h.occ_support t.read
    filter_upwards [h,s] with z hz sz
    by_cases k : t.F z = 0
    · simp [sz k]
    rw [mul_right_comm]
    exact ⟨mul_le_mul_of_nonneg_right (hz k).1 (t.occ.nonneg _),
      mul_le_mul_of_nonneg_right (hz k).2 (t.occ.nonneg _)⟩
  have l : L * t.r ≤ S.contact p j e t.occ G := by
    rw [r, Profile.mass, ← integral_const_mul]
    exact integral_mono_ae (t.occ.integrable.const_mul _) (integrable_contact ..)
      (g.mono fun _ v => v.1)
  have r : S.contact p j e t.occ G ≤ U * t.r := by
    rw [r, Profile.mass, ← integral_const_mul]
    exact integral_mono_ae (integrable_contact ..) (t.occ.integrable.const_mul _)
      (g.mono fun _ v => v.2)
  rw [abs_sub_le_iff, sub_mul]
  exact ⟨sub_le_sub hi l, sub_le_sub r lo⟩

end Tight
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
