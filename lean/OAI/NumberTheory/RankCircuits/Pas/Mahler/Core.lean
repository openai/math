module
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Binomial

/- This development builds on Mathlib’s forward difference and binomial rings. -/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Pas
open fwdDiff Function

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {m n : ℕ} {f g : ℤ → A}

/-- `f` is Mahler-polynomial of degree **less than** `m`. -/
def IsMahler (m : ℕ) (f : ℤ → A) : Prop := Δ_[1]^[m] f = 0

lemma isMahler_zero_iff : IsMahler 0 f ↔ f = 0 := Iff.rfl

lemma isMahler_succ_iff : IsMahler (m+1) f ↔ IsMahler m (Δ_[1] f) := Iff.rfl

lemma diff_zero : Δ_[(1:ℤ)] (0 : ℤ → A) = 0 :=
  fwdDiff_const 1 0

lemma diff_iter_map {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (p : F) (m : ℕ) (f : ℤ → A) (x : ℤ) :
    Δ_[1]^[m] (fun z => p (f z)) x = p (Δ_[1]^[m] f x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', fwdDiff, fwdDiff, ih, ih, map_sub]

namespace IsMahler

lemma mono (hf : IsMahler m f) (h : m ≤ n) : IsMahler n f := by
  induction n, h using Nat.le_induction with
  | base => assumption
  | succ n _ ih => rw [IsMahler, iterate_succ_apply', ih, diff_zero]

lemma zero : IsMahler m (fun _ => (0 : A)) :=
  (isMahler_zero_iff.mpr rfl).mono (Nat.zero_le m)

lemma const (a : A) : IsMahler 1 (fun _ => a) :=
  fwdDiff_const 1 a

lemma congr (hf : IsMahler m f) (h : ∀ x, f x = g x) : IsMahler m g := funext h ▸ hf

lemma add (hf : IsMahler m f) (hg : IsMahler m g) : IsMahler m (fun x => f x + g x) := by
  show Δ_[1]^[m] (f+g) = 0
  rw [fwdDiff_iter_add, hf, hg, add_zero]

lemma map (hf : IsMahler m f) {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (p : F) : IsMahler m (fun x => p (f x)) := by
  funext x
  rw [diff_iter_map, hf, Pi.zero_apply, map_zero]
  rfl

lemma post (hf : IsMahler m f) (p : A → B) (h : ∀ a b, p (a+b) = p a + p b) :
    IsMahler m (fun x => p (f x)) :=
  hf.map (AddMonoidHom.mk' p h)

lemma neg (hf : IsMahler m f) : IsMahler m (fun x => -f x) :=
  hf.post _ (fun _ _ => neg_add _ _)

lemma sub (hf : IsMahler m f) (hg : IsMahler m g) : IsMahler m (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} (s : Finset ι) {g : ι → ℤ → A}
    (h : ∀ i ∈ s, IsMahler m (g i)) : IsMahler m (fun x => ∑ i ∈ s, g i x) := by
  have hm : IsMahler m (∑ i ∈ s, g i) := by
    rw [IsMahler, fwdDiff_iter_finsetSum, Finset.sum_eq_zero h]
  exact hm.congr (fun _ => Finset.sum_apply _ _ _)

lemma shift (hf : IsMahler m f) (a : ℤ) : IsMahler m (fun x => f (x+a)) := by
  funext x
  rw [fwdDiff_iter_comp_add, hf]
  rfl

lemma diff (hf : IsMahler (m+1) f) : IsMahler m (Δ_[1] f) := hf

lemma diff_any (hf : IsMahler (m+1) f) (a : ℤ) : IsMahler m (Δ_[a] f) := by
  induction a using Int.induction_on with
  | zero => exact zero.congr (fun _ => by simp [fwdDiff])
  | succ i ih =>
    refine ((hf.diff.shift (i:ℤ)).add ih).congr (fun x => ?_)
    simp [fwdDiff, add_assoc]
  | pred i ih =>
    refine (ih.sub (hf.diff.shift (-↑i - 1))).congr (fun x => ?_)
    simp only [fwdDiff, add_assoc, sub_add_cancel]
    abel

lemma affine (hf : IsMahler m f) (a b : ℤ) : IsMahler m (fun x => f (a*x+b)) := by
  induction m generalizing f with
  | zero => rw [isMahler_zero_iff.mp hf]; exact zero
  | succ m ih =>
    rw [isMahler_succ_iff]
    refine (ih (hf.diff_any a)).congr (fun x => ?_)
    rw [fwdDiff, fwdDiff, mul_add, mul_one, add_right_comm _ b a]

lemma eq_const_of_diff_zero (h : Δ_[1] f = 0) (x : ℤ) : f x = f 0 := by
  have H (i : ℤ) : f (i+1) = f i := sub_eq_zero.mp (congrFun h i)
  induction x using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [H, ih]
  | pred i ih => rw [← H, sub_add_cancel, ih]

lemma eq_zero (hf : IsMahler m f) (h : ∀ i : Fin m, f i = 0) : f = 0 := by
  induction m generalizing f with
  | zero => exact hf
  | succ m ih =>
    have hd := ih hf.diff (fun i => by
      have h0 : f i = 0 := h i.castSucc
      have h1 : f (i+1) = 0 := by simpa using h i.succ
      rw [fwdDiff, h0, h1, sub_self])
    funext x
    rw [eq_const_of_diff_zero hd x]
    simpa using h 0

lemma ext (hf : IsMahler m f) (hg : IsMahler m g)
    (h : ∀ i : Fin m, f i = g i) : f = g :=
  sub_eq_zero.mp ((hf.sub hg).eq_zero (fun i => sub_eq_zero.mpr (h i)))

variable {C : Type*} [AddCommGroup C]

lemma bi {g : ℤ → B} (hf : IsMahler m f) (hg : IsMahler n g)
    (p : A → B → C) (hl : ∀ a a' b, p (a+a') b = p a b + p a' b)
    (hr : ∀ a b b', p a (b+b') = p a b + p a b') :
    IsMahler (m+n-1) (fun x => p (f x) (g x)) := by
  let L (b : B) := AddMonoidHom.mk' (fun a => p a b) (fun a a' => hl a a' b)
  let R (a : A) := AddMonoidHom.mk' (p a) (hr a)
  induction m generalizing f g n with
  | zero =>
    rw [isMahler_zero_iff.mp hf]
    exact zero.congr (fun x => (map_zero (L (g x))).symm)
  | succ m ihm =>
    induction n generalizing f g with
    | zero =>
      rw [isMahler_zero_iff.mp hg]
      exact zero.congr (fun x => (map_zero (R (f x))).symm)
    | succ n ihn =>
      rw [show m+1+(n+1)-1 = (m+n)+1 by omega, isMahler_succ_iff]
      refine (((ihm hf.diff (hg.shift 1)).mono (by omega)).add ((ihn hf hg.diff).mono
        (by omega))).congr (fun x => ?_)
      show L (g (x+1)) (f (x+1)-f x) + R (f x) (g (x+1)-g x) = _
      rw [map_sub, map_sub]
      exact sub_add_sub_cancel (p _ _) (p _ _) (p _ _)

variable {R : Type*} [Ring R]

lemma smul [Module R A] {f : ℤ → R} {g : ℤ → A}
    (hf : IsMahler m f) (hg : IsMahler n g) :
    IsMahler (m+n-1) (fun x => f x • g x) :=
  hf.bi hg _ add_smul smul_add

lemma mul {f g : ℤ → R} (hf : IsMahler m f) (hg : IsMahler n g) :
    IsMahler (m+n-1) (fun x => f x * g x) :=
  hf.smul hg

lemma smul_const [Module R A] {f : ℤ → R} (hf : IsMahler m f) (a : A) :
    IsMahler m (fun x => f x • a) :=
  hf.post (· • a) (fun _ _ => add_smul _ _ _)

lemma cast {f : ℤ → ℤ} (hf : IsMahler m f) (R : Type*) [Ring R] :
    IsMahler m (fun x => (f x : R)) :=
  hf.map (Int.castRingHom R)

end IsMahler

lemma diff_choose (j : ℕ) :
    Δ_[1] (fun x : ℤ => Ring.choose x (j+1)) = fun x => Ring.choose x j := by
  funext x
  rw [fwdDiff, Ring.choose_succ_succ, add_sub_cancel_right]

lemma isMahler_choose (j : ℕ) : IsMahler (j+1) (fun x => Ring.choose x j) := by
  induction j with
  | zero => simp only [Ring.choose_zero_right]; exact .const _
  | succ j ih => rw [isMahler_succ_iff, diff_choose]; exact ih

lemma isMahler_eval (a : Fin m → A) :
    IsMahler m (fun x => ∑ j : Fin m, Ring.choose x j • a j) :=
  .sum _ (fun j _ => ((isMahler_choose j).smul_const (a j)).mono j.isLt)

/-- Mahler coefficient. -/
def mcoeff (f : ℤ → A) (j : ℕ) : A := Δ_[1]^[j] f 0

lemma IsMahler.coeff_eq_zero (hf : IsMahler m f) {j : ℕ} (h : m ≤ j) :
    mcoeff f j = 0 :=
  congrFun (hf.mono h) 0

lemma newton_nat (f : ℤ → A) (i : Fin m) :
    f i = ∑ j : Fin m, Ring.choose (i : ℤ) j • mcoeff f j := by
  have h := shift_eq_sum_fwdDiff_iter 1 f i 0
  rw [zero_add, nsmul_one] at h
  simp only [h, Ring.choose_natCast, natCast_zsmul]
  rw [Fin.sum_univ_eq_sum_range (fun j => i.val.choose j • mcoeff f j)]
  refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  rw [Nat.choose_eq_zero_of_lt hj, zero_smul]

lemma IsMahler.newton (hf : IsMahler m f) (x : ℤ) :
    f x = ∑ j : Fin m, Ring.choose x j • mcoeff f j :=
  congrFun (hf.ext (isMahler_eval (fun j : Fin m => mcoeff f j)) (newton_nat f)) x

lemma mcoeff_eq_sum (f : ℤ → A) (i : Fin m) :
    mcoeff f i = ∑ j : Fin m, ((-1 : ℤ) ^ (i.val-j.val) * i.val.choose j) • f j := by
  let g (j : ℕ) := ((-1 : ℤ) ^ (i.val-j) * i.val.choose j) • f j
  rw [mcoeff, fwdDiff_iter_eq_sum_shift]
  simp_rw [zero_add, nsmul_one]
  show ∑ j ∈ Finset.range (i.val+1), g j = ∑ j : Fin m, g j
  rw [Fin.sum_univ_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono i.isLt) ?_
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [g, Nat.choose_eq_zero_of_lt hj]

lemma isMahler_periodic_one {p : ℕ} (hp : p.Prime)
    (h : ∀ x, f (x+p) = f x) (ht : p • f = 0) : IsMahler p f := by
  funext x
  have H := shift_eq_sum_fwdDiff_iter 1 f p x
  rw [nsmul_one, h, Finset.sum_range_succ, Nat.choose_self, one_smul,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos) ?_, Nat.choose_zero_right,
    one_smul, iterate_zero_apply] at H
  · simpa using H.symm
  intro j hj hj0
  obtain ⟨d, hd⟩ := hp.dvd_choose_self hj0 (Finset.mem_range.mp hj)
  have H' : p • Δ_[1]^[j] f = 0 := by
    rw [← fwdDiff_iter_const_smul, ht]
    exact IsMahler.zero
  rw [hd, mul_comm, mul_smul, show p • Δ_[1]^[j] f x = 0 from congrFun H' x, smul_zero]

lemma isMahler_periodic {p e : ℕ} (hp : p.Prime)
    (h : ∀ x, f (x+p) = f x) (ht : p^e • f = 0) : IsMahler (p*e) f := by
  induction e generalizing f with
  | zero =>
    rw [pow_zero, one_smul] at ht
    rw [ht]; exact .zero
  | succ e ih =>
    rw [Nat.mul_succ, add_comm, IsMahler, iterate_add_apply]
    apply isMahler_periodic_one hp
    · intro x; rw [← fwdDiff_iter_comp_add, funext h]
    rw [← fwdDiff_iter_const_smul]
    apply ih
    · simp only [Pi.smul_apply, h, implies_true]
    simpa only [pow_succ, mul_smul] using ht

end OAI.NumberTheory.RankCircuits.Pas
