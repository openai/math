module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Law
public import OAI.NumberTheory.RankCircuits.LT.Arch.Tune

/-!
# The killing polynomial

Encode Laurent variables by translations on functions. First multiply
`(T - X^σ - X^(-σ))` over all sign vectors. Then explicitly
symmetrize, trading each symmetric pair of powers in a single variable
for a shifted knob, creating base knobs as we go. Evaluate in any
monoid of operators obeying appropriate relations on test evaluations.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

namespace Chimes

variable {ι : Type}

private theorem product_aux (l : List (ι → ℤ)) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℝ) (n : J → ℕ) (x : J → (ι → ℤ)),
      ∑ j, (c j : ℂ) * (-2)^n j ≠ 0 ∧
      ∀ s ∈ l, ∀ Z : ℕ → (ι → ℤ) → ℂ,
        (∀ m a, Z (m+1) a = Z m (a+s) + Z m (a-s)) →
        ∑ j, c j * Z (n j) (x j) = 0 := by
  induction l with
  | nil => exact ⟨Unit,inferInstance, fun _ => 1,fun _ => 0,fun _ => 0,by simp⟩
  | cons e l ih =>
    obtain ⟨J,f,c,n,x,nz,h⟩ := ih
    refine ⟨J ⊕ J ⊕ J, inferInstance, Sum.elim c (Sum.elim (-c) (-c)),
      Sum.elim (fun j => n j + 1) (Sum.elim n n),
      Sum.elim x (Sum.elim (fun j => x j + e) (fun j => x j - e)), ?_, ?_⟩
    · refine ne_of_eq_of_ne ?_ (mul_ne_zero nz (show (-4:ℂ) ≠ 0 by norm_num))
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        Complex.ofReal_neg, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · intro s hs Z recur
      let D m a := Z (m+1) a - (Z m (a+e) + Z m (a-e))
      suffices ∑ j, c j * D (n j) (x j) = 0 by
        rw [← this]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
          Complex.ofReal_neg, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by unfold D; ring
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Finset.sum_eq_zero fun _ _ => by simp [D,recur]
      refine h s hs D (fun m a => ?_)
      unfold D
      rw [recur (m+1),recur m (a+e),recur m (a-e)]
      simp only [sub_eq_add_neg]
      rw [add_right_comm a e, add_right_comm a e, add_right_comm a (-e),
        add_right_comm a (-e)]
      ring

open Classical in
def tooth (i : ι) (m : ℤ) : ι → ℤ := fun j => if j = i then m else 0

/-- Vanishes whenever the beat and shift equations hold on a generator.
`Z A x` evaluates word `A` on the generator with an extra Laurent shift `x`. -/
def Killer (b : Chimes ι) (step : ι → ℝ) : Prop :=
  ∀ {M : Type} [Monoid M] (B : M) (A : ι × Knob → M) (Z : M → (ι → ℤ) → ℂ),
    (∀ k, Commute B (A k)) → (∀ k j, Commute (A k) (A j)) →
    (∀ P x, Z (P * B) x = Z P (x+1) + Z P (x-1)) →
    (∀ P x i (m : ℤ) h' h, Shifted h' h (m * step i) →
      Z (P * A (i,h')) x = (Z (P * A (i,h)) (x + tooth i m) +
        Z (P * A (i,h)) (x - tooth i m)) / 2) →
    ∑ j, b.coeff j * Z (B ^ b.exponent j * ((b.plays j).map A).prod) 0 = 0

lemma exists_killer [Finite ι] (step : ι → ℝ) :
    ∃ b : Chimes ι, b.response ≠ 0 ∧ b.Killer step := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨J,f,c,n,y,nz,H⟩ := product_aux
    (Finset.univ.toList.map (fun s : ι → Bool => fun i => if s i then 1 else -1))
  obtain ⟨bound, hb⟩ := (finite_range (fun t : J × ι => |y t.1 t.2 * step t.2|)).bddAbove
  obtain ⟨h,h'⟩ := exists_knob_shift bound
  have hh j i : ∃ k, Shifted k h (y j i * step i) := h' _ (hb ⟨(j,i),rfl⟩)
  choose k ek using hh
  let plays (l : List ι) j := l.reverse.map (fun i => (i,k j i))
  let e := (Fintype.equivFin J).symm
  refine ⟨⟨_,fun j => c (e j),fun j => n (e j),fun j => plays Finset.univ.toList (e j)⟩,
    ne_of_eq_of_ne (e.sum_comp (fun j => (c j:ℂ) * (-2)^n j)) nz, ?_⟩
  intro M _ B A Z cb ca beat sh
  let word P l j := P * B ^ n j * ((plays l j).map A).prod
  let Valid (l : List ι) (s : ι → ℤ) :=
    (∀ i ∈ l, s i = 0) ∧ ∀ i ∉ l, s i = 1 ∨ s i = -1
  suffices main : ∀ l, l.Nodup → ∀ s, Valid l s → ∀ P,
      ∑ j, c j * Z (word P l j) (y j * s) = 0 by
    specialize main Finset.univ.toList Finset.univ.nodup_toList 0 (by simp [Valid]) 1
    simp only [word,one_mul,mul_zero] at main
    exact (e.sum_comp _).trans main
  intro l
  induction l with
  | nil =>
    intro _ s hs P
    simp only [Valid] at hs
    have sign i := hs.2 i (by simp)
    have sqr : s * s = 1 := funext fun i => by rcases sign i with h|h <;> simp [h]
    simp only [word, plays, List.reverse_nil, List.map_nil, List.prod_nil, mul_one]
    refine H s (List.mem_map.mpr ⟨fun i => decide (s i = 1), by simp, funext fun i => by
      rcases sign i with h|h <;> norm_num [h]⟩) (fun m x => Z (P * B^m) (x * s)) ?_
    intro m x
    rw [pow_succ, ← mul_assoc, beat, add_mul, sub_mul, sqr]
  | cons i l ih =>
    intro nd s hs P
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp nd
    have plus (q : ℤ) (hq : q = 1 ∨ q = -1) : Valid l (s + tooth i q) := by
      constructor
      · intro j hj
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [tooth,ne, hs.1 j (List.mem_cons_of_mem i hj)]
      · intro j hj
        rcases eq_or_ne j i with rfl|ne
        · simpa [tooth,hs.1 j (by simp)]
        · simpa [tooth,ne] using hs.2 j (by simp [ne,hj])
    have hp := ih nd _ (plus 1 (.inl rfl)) (P * A (i,h))
    have hm := ih nd _ (plus (-1) (.inr rfl)) (P * A (i,h))
    refine Eq.trans ?_ ((congrArg (fun x : ℂ => x/2) (congrArg₂ (·+·) hp hm)).trans (by ring))
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have rot : word P l j * A (i,h) = word (P * A (i,h)) l j := by
      have comm : Commute (B ^ n j * ((plays l j).map A).prod) (A (i,h)) :=
        ((cb _).pow_left _).mul_left (Commute.list_prod_left _ _ (by
          intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; exact ca ..))
      unfold word
      rw [mul_assoc P, mul_assoc P, comm.eq]
      simp only [mul_assoc]
    have tooth₁ : y j * (s + tooth i 1) = y j * s + tooth i (y j i) := by
      ext v
      rcases eq_or_ne v i with rfl|ne
      · simp [tooth,mul_add]
      · simp [tooth,ne]
    have tooth₂ : y j * (s + tooth i (-1)) = y j * s - tooth i (y j i) := by
      ext v
      rcases eq_or_ne v i with rfl|ne
      · simp [tooth,mul_add,sub_eq_add_neg]
      · simp [tooth,ne]
    rw [show word P (i::l) j = word P l j * A (i,k j i) by simp [word,plays,mul_assoc],
      sh _ _ _ _ _ _ (ek j i), rot, tooth₁,tooth₂]
    ring

end Chimes
end Arch
end OAI.NumberTheory.RankCircuits.LT
