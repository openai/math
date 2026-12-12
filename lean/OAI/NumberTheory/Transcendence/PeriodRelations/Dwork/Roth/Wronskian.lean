module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A mixed Wronskian

Toward the index estimate. For a multivariate polynomial of separation
rank r between two sets of variables, there is a nonzero r-by-r
determinant of mixed divided derivatives, using orders less than r,
which factors between those two sets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth

open MvPolynomial

abbrev P (I : Type) := MvPolynomial I ℂ

variable {I : Type}

namespace Wr

variable {r : ℕ}

/-! ## Jet rank, by appending a row -/

/-- The ordinary product rule. -/
private lemma first (i : I) (p q : P I) :
    hasse (Finsupp.single i 1) (p * q) =
      hasse (Finsupp.single i 1) p * q + p * hasse (Finsupp.single i 1) q := by
  classical
  let e := Finsupp.single i 1
  have he : e ≠ 0 := by simp [e]
  have h : Finset.antidiagonal e = {(e,0), (0,e)} := by
    ext ⟨a,b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun h => ?_, by rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp⟩
    have hd := congrArg Finsupp.degree h
    simp [e] at hd
    rcases show a.degree = 0 ∨ b.degree = 0 by omega with ha|hb
    · rw [Finsupp.degree_eq_zero_iff] at ha
      simp_all
    · rw [Finsupp.degree_eq_zero_iff] at hb
      simp_all
  rw [hasse_mul, h, Finset.sum_pair (by simp [he])]
  simp [e]

/-- No polynomial vectors killing all low-order jets. -/
private lemma jet_kernel {p : Fin r → P I} (hp : LinearIndependent ℂ p)
    (s : Finset (Fin r)) (a : Fin r → P I) (ha : ∀ j ∉ s, a j = 0)
    (he : ∀ n : I →₀ ℕ, n.degree < s.card → ∑ j, a j * hasse n (p j) = 0) :
    ∀ j, a j = 0 := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    intro k
    by_contra hk
    have hks : k ∈ s := by_contra fun h => hk (ha k h)
    let err (n : I →₀ ℕ) := ∑ j, a j * hasse n (p j)
    have step (i : I) :
        ∀ n, err n = 0 → err (n + Finsupp.single i 1) = 0 := by
      let u := Finsupp.single i 1
      let b j := a k * hasse u (a j) - (hasse u (a k)) * a j
      have db (n : I →₀ ℕ) (hn : err n = 0) :
          ∑ j, b j * hasse n (p j) =
            -(a k * ↑((n + u).choose n) * err (n + u)) := by
        calc
          _ = a k * hasse u (err n) - hasse u (a k) * err n -
              a k * ↑((n + u).choose n) * err (n + u) := by
            simp only [err, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j _
            unfold b
            rw [first, hasse_hasse, add_comm u n, nsmul_eq_mul]
            ring
          _ = _ := by simp [hn]
      have hb : ∀ j, b j = 0 := by
        apply ih (s.erase k) (Finset.erase_ssubset hks)
        · intro j hj
          by_cases h : j = k
          · subst j; simp [b, mul_comm]
          · simp [h] at hj
            simp [b, ha j hj]
        · intro n hn
          rw [Finset.card_erase_of_mem hks] at hn
          have hm : err (n + u) = 0 := he _ (by simp [u]; omega)
          rw [db n (he _ (by omega)), hm, mul_zero, neg_zero]
      intro n hn
      have hc : (↑((n + u).choose n) : P I) ≠ 0 := by
        exact_mod_cast (Finsupp.choose_ne_zero_iff.mpr (show n ≤ n + u from le_self_add))
      have zz := (db n hn).symm
      simpa [hb, hk, hc] using zz
    have herr (n : I →₀ ℕ) : err n = 0 := by
      induction n using Finsupp.induction_add_single_one with
      | zero => exact he _ (by simpa using Finset.card_pos.mpr ⟨_, hks⟩)
      | add_single _ i h => exact step i _ h
    apply hk
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    refine Fintype.linearIndependent_iff.mp hp (fun j => eval x (a j)) ?_ k
    let q := ∑ j, eval x (a j) • p j
    have hq : translate x q = 0 := by
      ext n
      change MvPolynomial.coeff n (translate x q) = 0
      rw [coeff_translate]
      simp only [q, map_sum, map_smul]
      simpa [q, err, smul_eq_C_mul] using congrArg (eval x) (herr n)
    simpa [translate_translate] using congrArg (translate (-x)) hq

/-- Jet rows have full rank generically; the chosen orders obey
an individual bound. -/
lemma wronskian_aux {p : Fin r → P I} (hp : LinearIndependent ℂ p) :
    ∃ K : Fin r → I →₀ ℕ, (∀ i, (K i).degree + i.val < r) ∧
      (Matrix.of fun i j => hasse (K i) (p j)).det ≠ 0 := by
  induction r with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ r ih =>
    obtain ⟨K, hk, hK⟩ := ih (hp.comp Fin.succ (Fin.succ_injective r))
    by_contra! hy
    let a (j : Fin (r+1)) :=
      (-1) ^ j.val *
      (Matrix.of fun i l => hasse (K i) (p (j.succAbove l))).det
    have ha : a 0 = 0 := by
      refine jet_kernel hp Finset.univ a (by simp) ?_ 0
      intro n hn
      simp at hn
      rw [← hy (Fin.cons n K) (by
        intro i
        cases i using Fin.cases
        · simpa using hn
        · rename_i i; simp; have := hk i; omega)]
      rw [Matrix.det_succ_row_zero]
      simp [a, Matrix.submatrix, mul_right_comm]
    simp [a] at ha
    exact hK ha

end Wr

def InBox (S : Finset I) (n : I →₀ ℕ) : Prop := ∀ i ∉ S, n i = 0

def Uses (S : Finset I) (p : P I) : Prop := ∀ n ∈ p.support, InBox S n

variable {S T : Finset I} {p q : P I} {n m : I →₀ ℕ}

namespace InBox

lemma mono (h : InBox S n) (g : m ≤ n) : InBox S m :=
  fun i hi => Nat.eq_zero_of_le_zero ((g i).trans_eq (h i hi))

lemma unique {a b : I →₀ ℕ} (hn : InBox S n) (hm : InBox T m)
    (ha : InBox S a) (hb : InBox T b) (hd : Disjoint S T)
    (h : a + b = n + m) : (a,b) = (n,m) := by
  have : a = n := by
    ext i
    by_cases hi : i ∈ S
    · have hi' := Finset.disjoint_left.1 hd hi
      simpa [hb i hi', hm i hi'] using congrArg (fun z : I →₀ ℕ => z i) h
    · rw [ha i hi, hn i hi]
  subst a
  rw [add_left_cancel h]

end InBox

namespace Uses

lemma of_jet (hp : Uses S p) (hn : hasse n p ≠ 0) : InBox S n :=
  let ⟨_, hk, hle⟩ := exists_le_of_hasse_ne_zero hn
  (hp _ hk).mono hle

lemma jet (hp : Uses S p) (n : I →₀ ℕ) : Uses S (hasse n p) :=
  fun _ h => (hp _ (mem_support_of_mem_support_hasse h)).mono le_self_add

lemma shift (hp : Uses S p) (x : I → ℂ) : Uses S (translate x p) := by
  intro k hk
  exact hp.of_jet ((mem_support_hasseSeries ..).mp (support_translate_subset _ _ hk))

lemma coeff (hp : Uses S p) (hq : Uses T q) (hd : Disjoint S T)
    (hn : InBox S n) (hm : InBox T m) :
    coeff (n+m) (p*q) = coeff n p * coeff m q := by
  classical
  unfold MvPolynomial.coeff
  rw [coeff_mul, Finset.sum_eq_single_of_mem (n,m) (by simp)]
  rintro ⟨a,b⟩ hab hne
  contrapose! hne
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hne
  exact hn.unique hm (hp _ (mem_support_iff.mpr ha))
    (hq _ (mem_support_iff.mpr hb)) hd (Finset.mem_antidiagonal.mp hab)

lemma mixed (hp : Uses S p) (hq : Uses T q) (hd : Disjoint S T)
    (hn : InBox S n) (hm : InBox T m) :
    hasse (n+m) (p*q) = hasse n p * hasse m q := by
  apply MvPolynomial.funext
  intro x
  simpa only [coeff_translate, ← map_mul] using
    (hp.shift x).coeff (hq.shift x) hd hn hm

lemma iff : Uses S p ↔ ∀ i ∉ S, p.degreeOf i = 0 := by
  simp only [← Nat.le_zero, degreeOf_le_iff, Uses, InBox]
  grind

lemma mono {n : I →₀ ℕ} (hn : InBox S n) (z : ℂ) : Uses S (monomial n z) := by
  classical
  intro k hk
  simp [mem_support_iff, coeff_monomial] at hk
  exact hk.1 ▸ hn

lemma const (z : ℂ) : Uses S (C z) := mono (n := 0) (fun _ _ => rfl) z

def sub (S : Finset I) : Subalgebra ℂ (P I) where
  carrier := {p | Uses S p}
  zero_mem' := iff.mpr (by simp)
  one_mem' := iff.mpr (by simp)
  add_mem' hp hq := iff.mpr fun i hi => Nat.eq_zero_of_le_zero <|
    (degreeOf_add_le ..).trans (max_le (iff.mp hp i hi).le (iff.mp hq i hi).le)
  mul_mem' hp hq := iff.mpr fun i hi => Nat.eq_zero_of_le_zero <|
    (degreeOf_mul_le ..).trans (by rw [iff.mp hp i hi, iff.mp hq i hi, add_zero])
  algebraMap_mem' := const

lemma det {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J (P I))
    (h : ∀ i j, Uses S (M i j)) : Uses S M.det := by
  let N : Matrix J J (sub S) := Matrix.of fun i j => ⟨_, h i j⟩
  have hm : (sub S).val N.det = M.det := ((sub S).val : _ →+* P I).map_det N
  rw [← hm]
  exact N.det.property

lemma wronskian {r : ℕ} {f : Fin r → P I} (hu : ∀ j, Uses S (f j))
    (hl : LinearIndependent ℂ f) :
    ∃ K : Fin r → I →₀ ℕ,
      (∀ i, InBox S (K i) ∧ (K i).degree + i.val < r) ∧
      (Matrix.of fun i j => hasse (K i) (f j)).det ≠ 0 := by
  obtain ⟨K,hK,h⟩ := Wr.wronskian_aux hl
  refine ⟨K, fun i => ⟨?_, hK i⟩, h⟩
  by_contra v
  apply h
  apply Matrix.det_eq_zero_of_row_eq_zero (i := i)
  intro j
  exact not_ne_iff.mp (mt (hu j).of_jet v)

end Uses

namespace Wr

private def Factor (S T : Finset I) (p : P I) (r : ℕ) : Prop :=
  ∃ a b : Fin r → P I, (∀ i, Uses S (a i)) ∧ (∀ i, Uses T (b i)) ∧
    p = ∑ i, a i * b i

private lemma flip {r : ℕ} (h : Factor S T p r) : Factor T S p r := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨b,a,hb,ha, Finset.sum_congr rfl fun _ _ => mul_comm ..⟩

private lemma li {r : ℕ} {a b : Fin r → P I}
    (ha : ∀ i, Uses S (a i)) (hb : ∀ i, Uses T (b i))
    (he : p = ∑ i, a i * b i)
    (hmin : ∀ n < r, ¬Factor S T p n) :
    LinearIndependent ℂ a := by
  cases r with
  | zero => simp
  | succ r =>
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    by_contra h
    let c j := b j - C (w j) * (C ((w i)⁻¹) * b i)
    have hi : c i = 0 := by
      unfold c; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h, map_one, one_mul, sub_self]
    apply hmin r (by omega)
    refine ⟨a ∘ i.succAbove, c ∘ i.succAbove, fun j => ha _, fun j =>
      (Uses.sub T).sub_mem (hb _) ((Uses.sub T).mul_mem (Uses.const _)
        ((Uses.sub T).mul_mem (Uses.const _) (hb _))), ?_⟩
    have hsum : ∑ j, a j * c j = p := by
      simp only [c, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← he, mul_comm (a _) (C _)]
      simp only [smul_eq_C_mul] at hw
      rw [hw, zero_mul, zero_mul, sub_zero]
    rw [Fin.sum_univ_succAbove _ i, hi, mul_zero, zero_add] at hsum
    exact hsum.symm

private lemma seed [DecidableEq I] (i : I) (hp : Uses (insert i T) p) :
    Factor {i} T p (p.degreeOf i + 1) := by
  let N := p.degreeOf i + 1
  let a (j : Fin N) := Finsupp.single i j.val
  let b (k : I →₀ ℕ) := k.erase i
  refine ⟨fun j => monomial (a j) 1, fun j => ∑ k ∈ p.support,
    if k i = j.val then monomial (b k) (coeff k p) else 0,
    fun j => Uses.mono ?_ _, fun j => (Uses.sub T).sum_mem ?_, ?_⟩
  · intro z hz
    simp at hz
    simp [a, Ne.symm hz]
  · intro k hk
    split
    · apply Uses.mono
      intro x hx
      by_cases g : x = i
      · simp [b, g]
      · simp [b, g, hp k hk x (by simp [g, hx])]
    · exact (Uses.sub T).zero_mem
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (p.as_sum.trans (Finset.sum_congr rfl ?_))
    intro k hk
    let j : Fin N := ⟨k i, Nat.lt_succ_of_le ((degreeOf_le_iff ..).mp le_rfl k hk)⟩
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · have e : a j + b k = k := Finsupp.single_add_erase ..
      rw [ite_eq_left rfl, monomial_mul_monomial, one_mul, e]
    intro j' _ h
    rw [ite_eq_right (fun e => h (Fin.ext e.symm)), mul_zero]

/-- A mixed Wronskian factors nontrivially between the distinguished
variable and all the rest. -/
theorem split [DecidableEq I] (i : I) (hi : i ∉ T) (hp : Uses (insert i T) p)
    (hne : p ≠ 0) :
    ∃ (r : ℕ) (_ : 0 < r) (_ : r ≤ p.degreeOf i + 1)
      (K L : Fin r → I →₀ ℕ),
      (∀ j, InBox {i} (K j) ∧ (K j).degree + j.val < r) ∧
      (∀ k, InBox T (L k) ∧ (L k).degree + k.val < r) ∧
      ∃ q u : P I, Uses {i} q ∧ Uses T u ∧ q ≠ 0 ∧ u ≠ 0 ∧
        q * u = (Matrix.of fun j k => hasse (K j + L k) p).det := by
  classical
  obtain ⟨r, ⟨a,b,ha,hb,he⟩, hr⟩ :=
    Nat.findX (p := Factor {i} T p) ⟨_, seed i hp⟩
  have hli := li ha hb he hr
  have hli' := li hb ha (p := p)
    (he.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..))
    (fun n hn g => hr n hn (flip g))
  obtain ⟨K,hK,hA⟩ := Uses.wronskian ha hli
  obtain ⟨L,hL,hB⟩ := Uses.wronskian hb hli'
  refine ⟨r, ?_, ?_, K,L,hK,hL, _,_,
    Uses.det (Matrix.of fun k l => hasse (K k) (a l)) (fun _ j => (ha j).jet _),
    Uses.det (Matrix.of fun k l => hasse (L k) (b l)) (fun _ j => (hb j).jet _), hA,hB, ?_⟩
  · by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact hne (by simpa using he)
  · exact le_of_not_gt (fun h => hr _ h (seed i hp))
  · rw [← Matrix.det_transpose (Matrix.of fun k l => hasse (L k) (b l))]
    rw [← Matrix.det_mul, he]
    congr 1
    ext j k : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, map_sum]
    exact Finset.sum_congr rfl fun x _ =>
      ((ha x).mixed (hb x) (by simp [hi]) (hK j).1 (hL k).1).symm

end Wr
end OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth
