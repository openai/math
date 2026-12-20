module
public import OAI.NumberTheory.ShaFiniteness.Seed.Distance
public import OAI.NumberTheory.RankCircuits.EC.Parameter
public import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary
public import OAI.NumberTheory.ShaFiniteness.Twist.Basic

/-!
# The blocks in a template of prescribed local splitting

For the auxiliary point, the desired local divisor has degree M².
By base-(two or three)^2 expansion this is a sum of few squares
of powers prime to the residue characteristic; each square gives
a block (translated grid). We choose centers with quantitative
pairwise separation even modulo these grids, and summing to zero
with these squares as weights.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


namespace Seed

lemma two_le_twoOrThree (q) : 2 ≤ twoOrThree q := by unfold twoOrThree; split <;> decide

lemma twoOrThree_le (q) : twoOrThree q ≤ 3 := by unfold twoOrThree; split <;> decide

lemma twoOrThree_coprime (q : Nat.Primes) : Nat.Coprime q.val (twoOrThree q) := by
  unfold twoOrThree
  split
  · rename_i h; rw [h]; decide
  · exact (Nat.coprime_primes q.prop Nat.prime_two).mpr ‹_›

lemma twoOrThree_unit {q : Nat.Primes} (e : Pad q) (j : ℕ) :
    (World.fin e).v ((twoOrThree q ^ j : ℕ) : ℂ) = 1 :=
  (World.v_nat_unit ..).mpr (q.prop.coprime_iff_not_dvd.mp ((twoOrThree_coprime q).pow_right j))

namespace Aux

private lemma squares {ℓ : ℕ} (h : 0 < ℓ) (d n : ℕ) (hn : n < (ℓ^2)^d) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ),
      (∀ i, k i ∣ ℓ^d) ∧ Fintype.card ι ≤ ℓ^2*d ∧ ∑ i, k i ^ 2 = n := by
  induction d generalizing n with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff] at hn
    exact ⟨Fin 0,inferInstance,Fin.elim0,by simp [hn]⟩
  | succ d ih =>
    rw [pow_succ] at hn
    obtain ⟨ι,_,k,hk,hc,hs⟩ := ih (n / ℓ^2) ((Nat.div_lt_iff_lt_mul (pow_pos h _)).mpr hn)
    refine ⟨Fin (n % ℓ^2) ⊕ ι,inferInstance,
      Sum.elim (fun _ => 1) (fun i => ℓ * k i),?_,?_,?_⟩
    · rintro (_|i)
      · exact one_dvd _
      · rw [pow_succ' ℓ d]
        exact mul_dvd_mul_left _ (hk i)
    · rw [Fintype.card_sum,Fintype.card_fin,Nat.mul_succ,add_comm (_ * d)]
      exact add_le_add (Nat.mod_lt _ (pow_pos h _)).le hc
    · simpa [mul_pow,←Finset.mul_sum,hs] using Nat.mod_add_div n (ℓ^2)

private lemma squares_param (u : Param) (q : Nat.Primes) (m : ℕ) (hm : 2 ≤ m)
    (hlog : Real.log m ≤ u.P ^ 103) :
    ∃ (d : ℕ) (ι : Type) (_ : Fintype ι) (k : ι → ℕ),
      (∀ i, k i ∣ twoOrThree q ^ d) ∧
      (Fintype.card ι : ℝ) + 2 ≤ u.P ^ 104 ∧
      2 + ∑ i, k i ^ 2 = m^2 := by
  let d := ⌈100 * u.P ^ 103⌉₊
  obtain ⟨ι,_,k,hk,hc,hs⟩ := squares (ℓ := twoOrThree q)
    (by have := two_le_twoOrThree q; omega) d (m^2-2)
    ((Nat.sub_le ..).trans_lt (by unfold d; money [two_le_twoOrThree q]))
  refine ⟨d,ι,inferInstance,k,hk,?_,?_⟩
  · unfold d at hc; money [twoOrThree_le q]
  · rw [hs, Nat.add_sub_cancel' (by nlinarith)]

variable {E : Geo} {q : Nat.Primes} {e : Pad q} {k : ℕ}

private lemma far {P Q : Pt} (h : E.rho (.fin e) P < E.rho (.fin e) Q) :
    E.rho (.fin e) (P-Q) = E.rho (.fin e) Q := by
  have hd : dst E e P 0 < dst E e 0 Q := by simpa [dst]
  simpa [dst] using dst_far hd

private lemma depth (hk : (World.fin e).v (k : ℂ) = 1) (n : ℕ) (hn : 0 < n) :
    ∃ P ∈ Defined E (padQ e), E.rho (.fin e) (k • P) = rad q ^ n := by
  obtain ⟨P,hp,h⟩ := exists_depth E e n hn
  exact ⟨P,hp,(E.rho_unit _ (h.trans_lt (pow_lt_one₀ (rad_pos q).le (rad_lt q) hn.ne')) hk).trans h⟩

private lemma pair (hk : (World.fin e).v (k : ℂ) = 1)
    (D : Pt) (hD : D ∈ Defined E (padQ e)) :
    ∃ U ∈ Defined E (padQ e), ∃ V ∈ Defined E (padQ e), U+V = D ∧
      rad q ^ 3 ≤ E.rho (.fin e) (k • U) ∧ rad q ^ 3 ≤ E.rho (.fin e) (k • V) ∧
      rad q ^ 3 ≤ E.rho (.fin e) (k • U - k • V) := by
  have h3 : rad q ^ 3 < rad q ^ 2 := pow_lt_pow_right_of_lt_one₀ (rad_pos q) (rad_lt q) (by decide)
  rcases lt_or_ge (E.rho (.fin e) (k • D)) (rad q ^ 2) with h | h
  · obtain ⟨U,hu,hr⟩ := depth (E := E) hk 1 (by decide)
    rw [pow_one] at hr
    have ht := (rad_sq q).trans_eq hr.symm
    refine ⟨U,hu,D-U,AddSubgroup.sub_mem _ hD hu,by abel,(h3.trans ht).le,?_,?_⟩
    · rw [smul_sub,far (h.trans ht)]
      exact (h3.trans ht).le
    have hb := ((World.fin e).v_nat_both 2 (by decide)).2.1
    have hd : rad q ^ 2 ≤ E.rho (.fin e) ((2:ℕ) • k • U) := by
      unfold rad at *
      rw [E.rho_exact _ _ (by mist only [hr,hb,q.prop.two_le])]
      mist only [hr,hb,q.prop.two_le]
    rw [smul_sub,show k • U - (k • D - k • U) = (2:ℕ) • k • U - k • D by rw [two_smul]; abel,
      E.rho_sub_swap,far (h.trans_le hd)]
    exact h3.le.trans hd
  · obtain ⟨U,hu,hr⟩ := depth (E := E) hk 3 (by decide)
    have hb : E.rho (.fin e) (k • (D-U)) = E.rho (.fin e) (k • D) := by
      rw [smul_sub,E.rho_sub_swap]
      exact far ((hr.trans_lt h3).trans_le h)
    refine ⟨U,hu,D-U,AddSubgroup.sub_mem _ hD hu,by abel,hr.ge,h3.le.trans (h.trans_eq hb.symm),?_⟩
    rw [far ((hr.trans_lt h3).trans_le (h.trans_eq hb.symm)),hb]
    exact h3.le.trans h

private def cons {ι α : Type} (x : α) (f : ι → α) : Option ι → α
  | none => x
  | some i => f i

private lemma pairwise_cons {ι : Type} {X : Pt} {A : ι → Pt} {r : ℝ}
    (h : Pairwise fun i j => r < E.rho (.fin e) (k • A i - k • A j))
    (hX : ∀ i, r < E.rho (.fin e) (k • A i - k • X)) :
    Pairwise fun i j => r < E.rho (.fin e) (k • cons X A i - k • cons X A j) := by
  rintro (_|i) (_|j) hn
  · contradiction
  · rw [E.rho_sub_swap]
    exact hX j
  · exact hX i
  · exact h (fun h => hn (congrArg some h))

private lemma spots (hk : (World.fin e).v (k : ℂ) = 1)
    (ι : Type) [Fintype ι] (c : ι → ℕ)
    (D : Pt) (hD : D ∈ Defined E (padQ e)) :
    ∃ A : Option (Option ι) → Pt, (∀ i, A i ∈ Defined E (padQ e)) ∧
      ∑ i, cons 1 (cons 1 c) i ^ 2 • A i = D ∧
      Pairwise fun i j =>
        rad q ^ (Fintype.card ι + 6) < E.rho (.fin e) (k • A i - k • A j) := by
  let n := Fintype.card ι + 6
  have anti {i j : ℕ} (h : i < j) := pow_lt_pow_right_of_lt_one₀ (rad_pos q) (rad_lt q) h
  have h3 : rad q ^ n < rad q ^ 3 := anti (by omega)
  let f := Fintype.equivFin ι
  choose A hA hr using fun i => depth (E := E) hk ((f i).val + 5) (by omega)
  let S := ∑ i, c i ^ 2 • A i
  let G := Defined E (padQ e)
  have hS : S ∈ G := G.sum_mem fun i _ => G.nsmul_mem (hA i) _
  obtain ⟨U,hu,V,hv,hs,hru,hrv,hsep⟩ := pair hk _ (G.sub_mem hD hS)
  have farA (i) {X} (hX : rad q ^ 3 ≤ E.rho (.fin e) (k • X)) :
      rad q ^ n < E.rho (.fin e) (k • A i - k • X) := by
    rw [far (((hr i).trans_lt (anti (by omega))).trans_le hX)]
    exact h3.trans_le hX
  have ord {i j} (h : f j < f i) :
      rad q ^ n < E.rho (.fin e) (k • A i - k • A j) := by
    rw [far (((hr i).trans_lt (anti (by omega))).trans_eq (hr j).symm), hr]
    exact anti (by omega)
  refine ⟨cons V (cons U A), ?_, ?_, pairwise_cons (pairwise_cons ?_ (fun i => farA i hru)) ?_⟩
  · rintro (_|_|i)
    · exact hv
    · exact hu
    · exact hA i
  · simp only [Fintype.sum_option,cons,one_pow,one_smul]
    change V + (U + S) = D
    rw [← add_assoc, add_comm V U, hs, sub_add_cancel]
  · intro i j hij
    rcases lt_or_gt_of_ne (f.injective.ne hij) with h|h
    · rw [E.rho_sub_swap]
      exact ord h
    · exact ord h
  · rintro (_|i)
    · exact h3.trans_le hsep
    · exact farA i hrv

/-- Choice of blocks and centers for a local template. -/
structure Blocks (T : Twist E) (m : ℕ) (e : Pad q) where
  ι : Type
  [ft : Fintype ι]
  i₀ : ι
  k : ι → ℕ
  d : ℕ
  dvd : ∀ i, k i ∣ twoOrThree q ^ d
  total : ∑ i, k i ^ 2 = m ^ 2
  C : ι → Pt
  defined : ∀ i, T.Defined (padQ e) (C i)
  sum : ∑ i, k i ^ 2 • C i = 0
  sep : Pairwise fun i j => rad q ^ (Fintype.card ι + 4) <
    E.rho (.fin e) ((twoOrThree q ^ d) • (C i - C j))

attribute [instance] Blocks.ft

lemma exists_blocks (T : Twist E) (u : Param) (e : Pad q) {m : ℕ} (hm : 2 ≤ m)
    (hk : T.Killed m) (hlog : Real.log m ≤ u.P ^ 103) :
    ∃ B : Blocks T m e, (Fintype.card B.ι : ℝ) ≤ u.P ^ 104 := by
  obtain ⟨d,ι,_,c,hc,hsize,ht⟩ := squares_param u q m hm hlog
  let s := T.ctr e
  have hs : -(m ^ 2 • s) ∈ Defined E (padQ e) := by
    intro g hg
    have he : E.auto g s + T.coc g = s := T.fix e g hg
    rw [map_neg,map_nsmul,show E.auto g s = s - T.coc g from eq_sub_of_add_eq he,
      smul_sub,sq,mul_smul,mul_smul,hk,smul_zero,sub_zero]
  obtain ⟨A,hA,hSum,hSep⟩ := spots (twoOrThree_unit e d) ι c _ hs
  let k := cons 1 (cons 1 c)
  have ht' : ∑ i, k i ^ 2 = m ^ 2 := by
    simpa [Fintype.sum_option,k,cons,←add_assoc] using ht
  refine ⟨⟨Option (Option ι), none,k,d,?_,ht',fun i => s + A i,
    fun i => (T.defined_ctr e).add (hA i),?_,?_⟩,?_⟩
  · rintro (_|_|i)
    · exact one_dvd _
    · exact one_dvd _
    · exact hc i
  · simp only [smul_add,Finset.sum_add_distrib,←Finset.sum_smul,ht']
    rw [hSum,add_neg_cancel]
  · intro i j hij
    simp only [add_sub_add_left_eq_sub,smul_sub,Fintype.card_option]
    exact hSep hij
  · change (Fintype.card (Option (Option ι)) : ℝ) ≤ _
    simp only [Fintype.card_option,Nat.cast_add,Nat.cast_one]
    linarith only [hsize]

end Aux
end Seed

end OAI.NumberTheory.ShaFiniteness
