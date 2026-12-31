module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Prod.Lex

/-!
# A length bound using a leading monomial

Think of a module M over R, killed by x^a and y^b. Let z be a combination
of monomials, where the lowest monomial x^i y^j occurring has a unit
coefficient. Then

    length M/zM ≤ (ib+ja) length M/(x,y)M

by filtering by monomials: the only contributions have at least one
exponent too low to be written as the leading term of a multiple of z.

Used in the chip Gauss estimate to simplify somewhat the proof of the
Units lemma in rational-effectivity.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chip

open Finset

variable {R : Type*} [CommRing R] {W : Type*} [LinearOrder W]

private def mon (x y : R) (i : ℕ × ℕ) : R := x^i.1 * y^i.2

private theorem mon_add (x y : R) (i j) :
    mon x y (i+j) = mon x y i * mon x y j := by
  simp [mon, pow_add, mul_mul_mul_comm (_ ^ i.1) (_ ^ j.1) (_ ^ i.2)]

variable {x y : R} {wt : ℕ × ℕ → W}
  {ι : Type*} {s : Finset ι} {c : ι → R} {d : ι → ℕ × ℕ} {t : ι}

private theorem rewrite_monomial {I : Ideal R} {p : ℕ × ℕ}
    (ht : t ∈ s) (hu : IsUnit (c t))
    (hl : ∀ i ∈ s, i ≠ t → ∀ q, wt (d t + q) < wt (d i + q))
    (hz : ∑ i ∈ s, mon x y (d i) * c i ∈ I)
    (h : ∀ v, wt p < wt v → mon x y v ∈ I)
    (hp : d t ≤ p) :
    mon x y p ∈ I := by
  classical
  obtain ⟨q,rfl⟩ : ∃ q, p = d t + q :=
    ⟨(p.1 - (d t).1, p.2 - (d t).2), Prod.ext (Nat.add_sub_of_le hp.1).symm
      (Nat.add_sub_of_le hp.2).symm⟩
  replace hz := I.mul_mem_left (mon x y q) hz
  rw [mul_sum] at hz
  simp_rw [← mul_assoc, ← mon_add, add_comm q] at hz
  rw [← add_sum_erase _ _ ht] at hz
  apply (I.mul_unit_mem_iff_mem hu).mp
  refine (I.add_mem_iff_left ?_).mp hz
  refine sum_induction _ _ (fun _ _ => I.add_mem) I.zero_mem ?_
  intro i hi
  obtain ⟨hne, hmem⟩ := mem_erase.mp hi
  exact I.mul_mem_right _ (h _ (hl i hmem hne q))

variable {a b : ℕ}

private theorem maximal_monomial {I : Ideal R}
    (hx : x^a ∈ I) (hy : y^b ∈ I) (h1 : (1:R) ∉ I)
    (wt : ℕ × ℕ → W) :
    ∃ p ∈ range a ×ˢ range b, mon x y p ∉ I ∧
      ∀ q, wt p < wt q → mon x y q ∈ I := by
  classical
  let u := (range a ×ˢ range b).filter (mon x y · ∉ I)
  have hu q (hq : mon x y q ∉ I) : q ∈ u := by
    refine mem_filter.mpr ⟨?_, hq⟩
    simp only [mem_product, mem_range]
    constructor <;> by_contra! hh <;> apply hq
    · apply I.mul_mem_right
      obtain ⟨_,he⟩ := pow_dvd_pow x hh
      rw [he]
      exact I.mul_mem_right _ hx
    · apply I.mul_mem_left
      obtain ⟨_,he⟩ := pow_dvd_pow y hh
      rw [he]
      exact I.mul_mem_right _ hy
  obtain ⟨p,hp,hmax⟩ := u.exists_max_image wt ⟨(0,0), hu _ (by simpa [mon] using h1)⟩
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  refine ⟨p,hp₁,hp₂,fun q hq => ?_⟩
  by_contra h
  exact (hmax q (hu q h)).not_gt hq

private theorem monomial_bound
    (hw : StrictMono wt)
    (ht : t ∈ s) (hu : IsUnit (c t))
    (hl : ∀ i ∈ s, i ≠ t → ∀ q, wt (d t + q) < wt (d i + q))
    {D : ℝ} (hD : 0 ≤ D)
    {T : Type*} (ann : T → Ideal R) (cost : T → ℝ)
    (zero : ∀ j, (1:R) ∈ ann j → cost j ≤ 0)
    (grow : ∀ j r, r * x ∈ ann j → r * y ∈ ann j →
      ∃ j', ann j ≤ ann j' ∧ r ∈ ann j' ∧ cost j ≤ cost j' + D)
    (k : T)
    (hx : x^a ∈ ann k) (hy : y^b ∈ ann k)
    (hz : ∑ i ∈ s, x^(d i).1 * y^(d i).2 * c i ∈ ann k) :
    cost k ≤ (↑(d t).1 * b + a * ↑(d t).2) * D := by
  suffices aux : ∀ u : Finset (ℕ × ℕ), ∀ j, ann k ≤ ann j →
      (∀ p ∈ range a ×ˢ range b, ¬ d t ≤ p → mon x y p ∉ ann j → p ∈ u) →
      cost j ≤ u.card * D by
    let A := range (d t).1 ×ˢ range b
    let B := range a ×ˢ range (d t).2
    refine (aux (A ∪ B) k le_rfl ?_).trans (mul_le_mul_of_nonneg_right ?_ hD)
    · simp only [mem_product, mem_range, Prod.le_def, A, B, mem_union]
      intros; omega
    · exact_mod_cast ((card_union_le A B).trans (by simp [A, B]))
  intro u
  induction u using strongInductionOn with
  | _ u ih =>
    intro j hkj hj
    by_cases h1 : (1:R) ∈ ann j
    · exact (zero j h1).trans (mul_nonneg (Nat.cast_nonneg _) hD)
    obtain ⟨p,hp,hnot,hmax⟩ := maximal_monomial (hkj hx) (hkj hy) h1 wt
    have hp' := hj p hp (mt (rewrite_monomial ht hu hl (hkj hz) hmax) hnot) hnot
    have nx (q : ℕ × ℕ) (hq : p < p + q) : mon x y p * mon x y q ∈ ann j := by
      rw [← mon_add]; exact hmax _ (hw hq)
    obtain ⟨j',hjj',hpj',hc⟩ := grow j (mon x y p)
      (by simpa [mon] using nx (1,0) (by simp [lt_iff_le_not_ge, Prod.le_def]))
      (by simpa [mon] using nx (0,1) (by simp [lt_iff_le_not_ge, Prod.le_def]))
    have hq := ih (u.erase p) (erase_ssubset hp') j' (hkj.trans hjj') (by
      intro q hq hn hqj
      refine mem_erase.mpr ⟨?_, hj q hq hn (mt (@hjj' _) hqj)⟩
      rintro rfl; exact hqj hpj')
    rw [← card_erase_add_one hp', Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact hc.trans (by gcongr)

/-- Box bound. `T` can be submodules, `cost` the quotient length,
`ann` the annihilator of quotient. `grow` says one can kill r at cost D
if rx and ry already killed. -/
public theorem box_bound
    (hd : Function.Injective d)
    (hc : ∀ i ∈ s, IsUnit (c i)) (ht : t ∈ s)
    {D : ℝ} (hD : 0 ≤ D)
    {T : Type*} (ann : T → Ideal R) (cost : T → ℝ)
    (zero : ∀ j, (1:R) ∈ ann j → cost j ≤ 0)
    (grow : ∀ j r, r * x ∈ ann j → r * y ∈ ann j →
      ∃ j', ann j ≤ ann j' ∧ r ∈ ann j' ∧ cost j ≤ cost j' + D)
    (k : T)
    (hx : x^a ∈ ann k) (hy : y^b ∈ ann k)
    (hz : ∑ i ∈ s, x^(d i).1 * y^(d i).2 * c i ∈ ann k) :
    cost k ≤ (↑(d t).1 * b + a * ↑(d t).2) * D := by
  let w (p : ℕ × ℕ) := p.1 * b + a * p.2
  let g p := toLex (w p, toLex p)
  have hg : StrictMono g := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := h.le
    simp only [g, Prod.Lex.lt_iff', ofLex_toLex]
    refine ⟨by unfold w; gcongr, fun _ => ⟨h₁, fun e => lt_of_le_of_ne h₂ ?_⟩⟩
    exact fun i => h.ne (Prod.ext e i)
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun i => g (d i)) ⟨_,ht⟩
  have hl : ∀ i ∈ s, i ≠ u → ∀ q, g (d u + q) < g (d i + q) := by
    intro i hi hne q
    have hl' : g (d u) < g (d i) := lt_of_le_of_ne (hmin i hi) fun e =>
      hne.symm (hd (congrArg (fun v => ofLex (ofLex v).2) e))
    have ww p : w (p + q) = w p + w q := by
      simp [w, add_mul, mul_add, add_add_add_comm (p.1*b) (q.1*b) (a*p.2)]
    simpa [g, Prod.Lex.lt_iff', ww] using hl'
  refine (monomial_bound hg hu (hc _ hu) hl hD ann cost zero grow k hx hy hz).trans
    (mul_le_mul_of_nonneg_right ?_ hD)
  exact_mod_cast (show w (d u) ≤ w (d t) from (Prod.Lex.le_iff'.mp (hmin _ ht)).1)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chip
