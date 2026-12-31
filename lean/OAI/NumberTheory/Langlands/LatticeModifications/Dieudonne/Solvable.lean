module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne.Digits
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Solving cyclic relations via digit lifting

For the action of a Frobenius polynomial on a block, take the minimum of
the weights `den * order(coefficient) + num * exponent`. Then the associated
graded action is an ordinary polynomial over the residue field, with one
(nonvanishing) term per minimizer. Thus:

* The action is surjective, by lifting.
* If the minimum is achieved at least twice, the residue polynomial is not a
  monomial so it has a nonzero root, which lifts.

Given a Frobenius polynomial with at least two terms, it is easy to find a
block where such a tie occurs.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne

open Function Digits Polynomial

variable {K k : Type} [Field K] [Field k]

section Field

variable [IsAlgClosed k] {P : k[X]} {i j : ℕ}

lemma residue_surj (hi : 0 < i) (hc : P.coeff i ≠ 0) :
    Surjective (fun u => P.eval u) := by
  intro v
  have h : (P - C v).coeff i ≠ 0 := by simpa [coeff_C, hi.ne'] using hc
  have hd := lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hi) (le_degree_of_ne_zero h)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (P - C v) hd.ne'
  exact ⟨u, by simpa [IsRoot, sub_eq_zero] using hu⟩

lemma residue_root (hne : i ≠ j) (hi : P.coeff i ≠ 0) (hj : P.coeff j ≠ 0) :
    ∃ u ≠ 0, P.eval u = 0 := by
  have hP : P ≠ 0 := fun h => hi (by rw [h, coeff_zero])
  by_contra! h
  have he := (IsAlgClosed.splits P).eq_prod_roots
  rw [Multiset.eq_replicate_of_mem (fun x hx =>
    of_not_not fun hn => h x hn ((mem_roots hP).mp hx))] at he
  simp only [Multiset.map_replicate, Multiset.prod_replicate, map_zero, sub_zero,
    C_mul_X_pow_eq_monomial] at he
  rw [he, coeff_monomial] at hi hj
  split at hi
  · rw [ite_eq_right (by omega)] at hj
    exact hj rfl
  · exact hi rfl

end Field

/-! ### Leading map -/


lemma lead_sum {A : Type} [AddCommGroup A] {D : Digits A k} {n : ℤ}
    {I : Type} {x : I → A} {u : I → k} (s : Finset I) (h : ∀ i, D.Lead (x i) n (u i)) :
    D.Lead (∑ i ∈ s, x i) n (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.lead_zero n
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

namespace Data

variable {σ : K →+* K} {p : K} {B : ℕ} (W : Data k σ p B) {n : ℕ}

variable (σ p) in
def evalOp (q : ℚ) (a : Fin n → K) :
    (Fin q.den → K) →+ (Fin q.den → K) where
  toFun x := ∑ i, a i • (shift σ p q)^[i.val] x
  map_zero' := by simp [iterate_fixed (map_zero _)]
  map_add' x y := by
    have h (j : ℕ) : (shift σ p q)^[j] (x+y) = (shift σ p q)^[j] x + (shift σ p q)^[j] y := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [iterate_succ_apply', ih, map_add, iterate_succ_apply', iterate_succ_apply']
    simp only [h, smul_add, Finset.sum_add_distrib]

def weight (q : ℚ) (v : Fin n → ℤ) (i : Fin n) : ℤ :=
  q.den * v i + q.num * i.val

theorem action [IsAlgClosed k] (q : ℚ) (a : Fin n → K) (v : Fin n → ℤ)
    (hv : ∀ i, a i ≠ 0 → ∃ u ≠ 0, W.D.Lead (a i) (v i) u)
    (i : Fin n) (hi : a i ≠ 0) (hmin : ∀ j, a j ≠ 0 → weight q v i ≤ weight q v j) :
    Surjective (evalOp σ p q a) ∧
    (∀ j, j ≠ i → a j ≠ 0 → weight q v j = weight q v i →
      ∃ x ≠ 0, evalOp σ p q a x = 0) := by
  let m := weight q v i
  let c j := if weight q v j = m then W.D.digit (a j) (v j) else 0
  let P := ∑ j : Fin n, monomial (B ^ j.val) (c j)
  have hinj : Injective (fun j : Fin n => B ^ j.val) :=
    (pow_right_strictMono₀ W.gt).injective.comp Fin.val_injective
  have nz (j) (hj : a j ≠ 0) (tie : weight q v j = m) : P.coeff (B ^ j.val) ≠ 0 := by
    obtain ⟨u, hu, hl⟩ := hv j hj
    have e (l : Fin n) : B ^ l.val = B ^ j.val ↔ l = j := hinj.eq_iff
    simpa [P, finsetSum_coeff, coeff_monomial, e, c, tie, hl.2] using hu
  have hs := residue_surj (pow_pos (zero_lt_one.trans W.gt) _) (nz i hi rfl)

  have gr {x t u} (hx : (W.D.block q).Lead x t u) :
      (W.D.block q).Lead (evalOp σ p q a x) (m+t) (P.eval u) := by
    have mono (j : Fin n) :
        (W.D.block q).Lead (a j • (shift σ p q)^[j.val] x) (m+t) (c j * u ^ (B ^ j.val)) := by
      by_cases h0 : a j = 0
      · simpa [c, h0, W.D.zero] using (W.D.block q).lead_zero (m+t)
      obtain ⟨b, -, hb⟩ := hv j h0
      have hl := W.lead_smul hb (W.lead_iterate hx j.val)
      rw [← add_assoc, ← weight] at hl
      have hle : m ≤ weight q v j := hmin j h0
      unfold c
      split
      · rename_i eq
        rw [eq] at hl
        rwa [hb.2]
      · rw [zero_mul]
        exact hl.lower (by omega)
    simp only [P, eval_finsetSum, eval_monomial]
    exact lead_sum Finset.univ mono

  constructor
  · intro y
    obtain ⟨t, ht⟩ := (W.D.block q).bounded y
    obtain ⟨u, hu⟩ := hs ((W.D.block q).digit y t)
    obtain ⟨x, hx, -⟩ := (W.D.block q).hensel (y := y) (u := u) (n := t-m) _ m _ gr hs
      (by rw [add_sub_cancel]; exact ⟨ht, hu.symm⟩)
    exact ⟨x, hx⟩
  · intro j hne hj ht
    obtain ⟨u, hu, z⟩ := residue_root (hinj.ne hne) (nz j hj ht) (nz i hi rfl)
    obtain ⟨x, hx, hl⟩ := (W.D.block q).hensel (y := 0) (u := u) (n := 0) _ m _ gr hs
      (by rw [z]; exact (W.D.block q).lead_zero _)
    exact ⟨x, hl.ne_zero hu, hx⟩

/-- Choose slope to balance two terms. -/
lemma tie (v : Fin (n+1) → ℤ) (p : Fin n → Prop) (hp : ∃ i, p i) :
    ∃ q : ℚ, q.den ≤ n ∧
      (∀ i, p i → weight q v (Fin.last n) ≤ weight q v i.castSucc) ∧
      (∃ i, p i ∧ weight q v (Fin.last n) = weight q v i.castSucc) := by
  classical
  let w := Fin.last n
  let a (i : Fin n) := v i.castSucc - v w
  let b (i : Fin n) : ℤ := n - (i.val : ℤ)
  have hb (i) : 0 < b i := by unfold b; omega
  let s (i : Fin n) : ℚ := (a i : ℚ) / b i
  obtain ⟨j, hj, min⟩ := (Finset.univ.filter p).exists_min_image s (by simpa [Finset.Nonempty])
  let q := s j
  have hd : q.den ≤ n := by
    have h : (q.den : ℤ) ≤ b j := Int.le_of_dvd (hb j) (by
      unfold q s
      rw [Rat.intCast_div_eq_divInt]
      exact Rat.den_dvd ..)
    unfold b at h
    omega
  have he (i) : weight q v i.castSucc - weight q v (Fin.last n) =
      a i * q.den - q.num * b i := by
    simp only [a, b, w, weight, Fin.val_castSucc, Fin.val_last]
    ring
  have hn : (0:ℚ) < q.den := by exact_mod_cast q.den_pos
  have hb' (i) : (0:ℚ) < b i := by exact_mod_cast hb i
  refine ⟨q, hd, fun i hi => ?_, j, (Finset.mem_filter.mp hj).2, ?_⟩
  · rw [← sub_nonneg, he, sub_nonneg]
    exact_mod_cast (div_le_div_iff₀ hn (hb' i)).mp
      (q.num_div_den.le.trans (min i (by simpa)))
  · rw [eq_comm, ← sub_eq_zero, he, sub_eq_zero, eq_comm]
    exact_mod_cast (div_eq_div_iff hn.ne' (hb' j).ne').mp q.num_div_den

lemma eval_snoc (q : ℚ) (a : Fin n → K) (x) :
    evalOp σ p q (Fin.snoc (fun i => -a i) 1) x =
    (shift σ p q)^[n] x - ∑ i : Fin n, a i • (shift σ p q)^[i.val] x := by
  unfold evalOp
  simp [Fin.sum_univ_castSucc, sub_eq_neg_add]

lemma exists_v (a : Fin n → K) :
    ∃ v : Fin n → ℤ, ∀ i, a i ≠ 0 → ∃ u ≠ 0, W.D.Lead (a i) (v i) u := by
  have h (i) : ∃ t, a i ≠ 0 → ∃ u ≠ 0, W.D.Lead (a i) t u := by
    by_cases hi : a i = 0
    · exact ⟨0, fun hn => (hn hi).elim⟩
    · obtain ⟨t, u, hl, hn⟩ := W.D.nonzero_lead hi
      exact ⟨t, fun _ => ⟨u, hn, hl⟩⟩
  exact Classical.skolem.mp h

include W

lemma surjective [IsAlgClosed k] (a : Fin n → K) (hne : ∃ i, a i ≠ 0) (q : ℚ) :
    Surjective (evalOp σ p q a) := by
  classical
  obtain ⟨v, hv⟩ := W.exists_v a
  obtain ⟨i, hi, hm⟩ := (Finset.univ.filter (fun i => a i ≠ 0)).exists_min_image (weight q v)
    (by simpa [Finset.Nonempty])
  exact (W.action q a v hv i (by simpa using hi) (fun j hj => hm j (by simpa))).1

public theorem solvable [IsAlgClosed k] : Solvable σ p where
  root {d} a ha := by
    let b : Fin (d+1) → K := Fin.snoc (fun i => -a i) 1
    obtain ⟨v, hv⟩ := W.exists_v b
    obtain ⟨q, qd, min, j, hj, he⟩ := tie v (fun i => b i.castSucc ≠ 0) (by simpa [b])
    obtain ⟨x, hx, hz⟩ :=
      (W.action q b v hv (Fin.last d) (by simp [b])
        (Fin.lastCases (fun _ => le_rfl) min)).2 j.castSucc (by simp) hj he.symm
    exact ⟨q, qd, x, hx, sub_eq_zero.mp ((eval_snoc q a x).symm.trans hz)⟩
  surj q {d} hd c := by
    let a : Fin d → K := fun i => if i = ⟨0, hd⟩ then c else 0
    intro y
    obtain ⟨x, hx⟩ := W.surjective (Fin.snoc (fun i => -a i) 1) ⟨Fin.last d, by simp⟩ q y
    rw [eval_snoc] at hx
    exact ⟨x, by simpa [a, ite_smul] using hx⟩

end Data
end OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne
