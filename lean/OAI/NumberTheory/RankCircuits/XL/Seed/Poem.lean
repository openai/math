module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Pivot
public import OAI.NumberTheory.RankCircuits.XL.Classic.Score
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open UpperHalfPlane hiding I
open OAI.NumberTheory.Transcendence.MixedTate.Modular ModularForm SlashAction
open scoped MatrixGroups ComplexConjugate

/-! Sums of translates using a single Euler recursion. -/
open Complex Function.Periodic
open scoped Real

namespace Echo
variable (E : Echo)

lemma bar_coeff (n : ℕ) : E.bar.coeff n = conj (E.coeff n) := by
  simp [coeff,conj_tsum,wordWt,logWt]

lemma spray_score : Classic.Score E.spray E.coeff := E.spray_sum

private lemma shifts (x : ℚ) : Classic.Score (E.spray ∣[(1:ℤ)] Umat x)
    (fun n ↦ E.coeff n * exp (2*π*I*x)^n) := by
  rw [show E.spray ∣[(1:ℤ)] Umat x = E.spray ∣[(2:ℤ)] Umat x by
    ext; rw [slash_U,slash_U]]
  exact E.spray_score.shift x

lemma period (a : ℤ) : E.spray ∣[(1:ℤ)] Umat a = E.spray := by
  have s := E.shifts a
  simp [mul_comm _ (a:ℂ)] at s
  exact s.unique_form E.spray_score

variable {p : ℕ} [Fact p.Prime]

def verse (x : ZMod p) := E.spray ∣[(1:ℤ)] Umat (x.val/p)

lemma verse_int (x : ℤ) : E.verse (x : ZMod p) = E.spray ∣[(1:ℤ)] Umat (x/p) := by
  unfold verse
  simpa using trans_same E.spray 1 (by simpa using E.period)
    (NeZero.pos p) (x : ZMod p).val x (by simp)

lemma verse_score (x : ZMod p) : Classic.Score (E.verse x)
    (fun n ↦ E.coeff n * ZMod.stdAddChar ((n:ZMod p)*x)) := by
  unfold verse
  convert E.shifts _ using 1
  ext n
  rw [show (n:ZMod p)*x = n • ((x.val : ℤ) : ZMod p) by simp,
    AddChar.map_nsmul_eq_pow,ZMod.stdAddChar_coe,mul_div_assoc,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Int.cast_natCast]

private lemma size_score {d : ℕ} (h : 0 < d) :
    Classic.Score (E.spray ∣[(1:ℤ)] Vmat d) (pushCoeff d E.coeff) := by
  have inj : Function.Injective (d * ·) := fun _ _ ↦ Nat.eq_of_mul_eq_mul_left h
  intro z
  rw [slash_V h,sub_self,zpow_zero,mul_one,← inj.hasSum_iff]
  · refine (E.spray_sum _).congr_fun (fun n ↦ ?_)
    rw [Function.comp_apply,push_mul h,pow_mul,qParam,qParam,smul_V h,← exp_nat_mul]
    congr 3
    ring
  intro n hn
  have : ¬ d ∣ n := fun ⟨_,e⟩ ↦ hn ⟨_,e.symm⟩
  simp [pushCoeff,this]

def Refrain (p : ℕ) (a o : ℂ) :=
  ∀ n, E.coeff (p*n) = a*E.coeff n - o*pushCoeff p E.coeff n

omit [Fact p.Prime] in
lemma bar_refrain {a o} (h : E.Refrain p a o) :
    E.bar.Refrain p (conj a) (conj o) := by
  intro n
  rw [bar_coeff,h,bar_coeff,map_sub,map_mul,map_mul,pushCoeff,pushCoeff]
  split <;> simp [bar_coeff]

lemma poem {a o} (h : E.Refrain p a o) :
    (∑ x : (ZMod p)ˣ, E.verse x.val) =
      ((p:ℂ)*a) • E.spray ∣[(1:ℤ)] Vmat p -
      ((p:ℂ)*o) • E.spray ∣[(1:ℤ)] Vmat (p^2) - E.spray := by
  rw [eq_sub_iff_add_eq]
  have zero : E.verse (0 : ZMod p) = E.spray := by simp [verse,U_zero,slash_one]
  conv_lhs => rhs; rw [← zero]
  rw [← sumUnits]
  have hp : 0 < p := NeZero.pos _
  refine (Classic.Score.sum E.verse_score _).unique_form ?_
  convert ((E.size_score hp).smul _).sub ((E.size_score (pow_pos hp 2)).smul _) using 1
  ext n
  rw [Finset.sum_apply]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm (n : ZMod p),← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  simp only [ZMod.natCast_eq_zero_iff]
  split
  next pn =>
    obtain ⟨n,rfl⟩ := pn
    have sqp : pushCoeff (p^2) E.coeff (p*n) = pushCoeff p E.coeff n := by
      simp only [pushCoeff,sq,mul_dvd_mul_iff_left hp.ne',Nat.mul_div_mul_left _ _ hp]
    rw [sqp,push_mul hp,h]
    ring
  next nd =>
    have : ¬ p^2 ∣ n := fun d ↦ nd (dvd_trans (dvd_pow_self _ (by decide)) d)
    simp [pushCoeff,this,nd]

def space (C : ℚ) (μ o : ℂ) (x y : ZMod p) :=
  (E.verse x) ∣[(1:ℤ)] pivot C p - (hookK C μ * o) • E.bar.verse y

variable {C : ℚ} {μ o : ℂ}

lemma space_sum (c : 0 < C) (s : Shunt E C μ) (un : o * conj o = 1)
    {a} (h : E.Refrain p a o) (unit : a = o * conj a)
    (u v : Equiv.Perm (ZMod p)ˣ) :
    (∑ i, E.space C μ o (u i).val (v i).val) = 0 := by
  have pu : 0 < p := NeZero.pos _
  have pos := pos_pivot c pu
  have b := s.resize c pu 1 (p^2) (one_mul _)
  rw [V_one,slash_one] at b
  unfold space
  rw [Finset.sum_sub_distrib,← sum_slash,← Finset.smul_sum,
    Equiv.sum_comp u (fun i ↦ E.verse i.val),Equiv.sum_comp v (fun i ↦ E.bar.verse i.val),
    E.poem h,E.bar.poem (E.bar_refrain h),
    slash_sub,slash_sub,rat_smul_slash pos,rat_smul_slash pos,
    s.resize c pu p p (sq _).symm,s.resize c pu (p^2) 1 (mul_one _),b,V_one,slash_one]
  ext z
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Nat.cast_one,Nat.cast_pow]
  have pn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pu.ne'
  field_simp
  suffices _ by exact mul_eq_zero_of_right _ this
  linear_combination (p:ℂ) * (E.bar.spray ∣[(1:ℤ)] Vmat p) z * unit +
    (p:ℂ) * (E.bar.spray ∣[(1:ℤ)] Vmat (p^2)) z * un

lemma space_formula (c : 0 < C) (s : Shunt E C μ)
    (γ : SL(2,ℤ)) (y : ℤ) (bot : γ 1 1 = p) (left : (γ 1 0 : ℚ) = C * y) :
    E.space C μ o (γ 0 1 : ZMod p) y =
      ((E.spray ∣[(1:ℤ)] γ - o • E.spray) ∣[(1:ℤ)] pivot C 1) ∣[(1:ℤ)] Umat (y/(p:ℚ)) := by
  rw [space,verse_int,verse_int,← gap_formula c (NeZero.pos _) γ y bot left,
    s.hook c,rat_smul_slash (pos_U _),smul_smul,mul_comm o]
