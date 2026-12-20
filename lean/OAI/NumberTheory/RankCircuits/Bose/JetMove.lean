module

public import OAI.NumberTheory.RankCircuits.Bose.Jet
public import OAI.NumberTheory.RankCircuits.Bose.Tap

/-! # Reader and device inequalities for dyadic splitting -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open Device hiding X
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis Polynomial

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

/-- Combining row tests, with pointwise-finite support (row can
see all coefficients of an input polynomial). -/
lemma bill_atom_le {A I J Y : Type} [AddCommMonoid A] [Module K A]
    {r : I → A →ₗ[K] K} {t : J → A →ₗ[K] K} {w : I → ℝ} {u : J → ℝ}
    {s : S} (D : Device S A)
    (f : I → Y → J) (g : I → Y → K)
    (he : ∀ i a, ∃ F : Finset Y, r i a = ∑ y ∈ F, t (f i y) a * g i y ∧
       ∀ y ∉ F, t (f i y) a * g i y = 0)
    (hw : ∀ i y, g i y ≠ 0 → w i + Real.log (v (g i y)) ≤ u (f i y)) :
    bill P (atom s w r) D ≤ bill P (atom s u t) D := by

  unfold bill price
  choose F he hz using he
  have hs i a : Function.support (fun y => t (f i y) a * g i y) ⊆ ↑(F i a) :=
    fun y h => by_contra fun h' => h (hz i a y h')
  refine P.sector_le_of_pull_contract_finsum
    ((Set.finite_singleton _).subset (Layout.supp_atom s Y))
    (fun z => (f z.1.1 z.2,z.1.2)) (fun z => g z.1.1 z.2)
    (read (atom s u t) D).isScore ?_ (Layout.At.pure (s:=s) ?_) ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨fun e => congrArg₂ f (h.1.1 e) (h.2 e), h.1.2⟩
  · exact fun _ _ h => congrArg₂ g (h.1.1 rfl) (h.2 rfl)
  · exact fun z => (F z.1 (D.val z.2)).finite_toSet.subset (hs z.1 (D.val z.2))
  · exact fun z => (he z.1 (D.val z.2)).trans
      (finsum_eq_sum_of_support_subset _ (hs z.1 (D.val z.2))).symm
  · intro i _ h
    change w _ + D.w _ + _ ≤ u _ + _
    rw [add_right_comm]
    exact add_le_add (hw _ _ h) le_rfl

end Device

namespace Jet

abbrev fine (s : S) (b : ℝ) {A : Type} (f : ℕ → A) :=
  atom s (fun n : ℕ => b*n) f

abbrev coarse (s : S) (b : ℝ) {A : Type} (f : Slot → A) :=
  atom s (fun a => 2*b*a.1) f

lemma encode_le (s : S) {b : ℝ} (hb : b ≤ 0) :
    Le P (coarse s b encode) ((fine s b (fun n => (X:K[X])^n)).bonus (-b)) := by
  refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
    (fun _ n => n) (fun a n => (encode a).coeff n)
    (fun a => Finset.range (2*a.1+2)) ?_ ?_
  · intro a
    change encode a = ∑ n ∈ Finset.range _, _ • (X:K[X])^n
    simp only [smul_eq_C_mul]
    exact as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (encode_degree _))
  · intro a n hn hv
    have hl := Real.log_nonpos (v.nonneg _) (encode_tight P.ultra a n)
    have hn' : (n:ℝ) ≤ 2*a.1+1 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    change 2*b*a.1 + _ ≤ b*n + _
    linarith [mul_le_mul_of_nonpos_left hn' hb]


lemma radix_le (s : S) {b : ℝ} (hb : 0 ≤ b) :
    Le P (fine s b (fun n => atPair (radix n))) ((coarse s b (pulse (K:=K))).bonus b) := by
  choose F hF using fun n => decompose (atPair (radix n : K[X]))
  refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
    (fun _ r => r) (fun n r => read r (atPair (radix n))) F hF ?_
  intro n a _ hv
  change ℕ at n
  change Slot at a
  have hl : Real.log (v (read a (atPair (radix n)))) ≤ 0 :=
    Real.log_nonpos (v.nonneg _) (pair_radix_tight P.ultra n _ _)
  have ha : ¬ a.1 < n/2 := fun h => hv (read_radix a n h)
  have hn : (n:ℝ) ≤ 2*a.1+1 := by exact_mod_cast (show n ≤ 2*a.1+1 by omega)
  change b*n + _ ≤ 2*b*a.1 + b
  linarith [mul_le_mul_of_nonneg_left hn hb]


lemma bill_pair_le (s : S) (D : Device S K[X]) :
    bill P (coarse s 0 (fun r => (read r).comp atPair.toLinearMap)) D ≤
      bill P (fine s 0 (lcoeff K)) D := by
  apply Device.bill_atom_le P D (fun _ n => n) (fun r n => read r (atPair (X ^ n)))
  · intro r p
    let F := Finset.range (p.natDegree+1)
    refine ⟨F, ?_, fun n hn => ?_⟩
    · have e : p = ∑ n ∈ F, p.coeff n • X^n := by
        simp only [smul_eq_C_mul]
        exact p.as_sum_range_C_mul_X_pow
      conv_lhs => rw [e]
      simp only [map_sum,map_smul,smul_eq_mul]
      rfl
    · have := coeff_eq_zero_of_natDegree_lt (show p.natDegree < n from
        Nat.le_of_not_gt (mt Finset.mem_range.mpr hn))
      simp [this]
  · intro r n _
    have hl : v (read r (atPair (X^n))) ≤ 1 := by
      rw [read_apply,map_pow,Pi.pow_apply]
      exact (atPair_X_tight P.ultra _).pow P.ultra _ _
    simpa using Real.log_nonpos (v.nonneg _) hl


theorem bill_radix (s : S) {b : ℝ} (hb : b ≤ 0) :
    ∃ r : ℕ → ((Bool → K[X]) →ₗ[K] K),
      (∀ n p, p.natDegree ≤ n → r n (atPair p) = p.coeff n) ∧
      ∀ D, bill P (fine s b r) D ≤ bill P (coarse s b read) D := by
  choose w hw he using reconstruction P.ultra
  refine ⟨_,he,fun D => ?_⟩
  apply Device.bill_atom_le P D (fun _ => spot)
    (fun n i => if i ≤ n then w n i else 0)
  · intro n f
    refine ⟨Finset.range (n+1), ?_, fun i hi => ?_⟩
    · rw [reconstruct,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
          LinearMap.smul_apply,smul_eq_mul,mul_comm]
    · rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi),mul_zero]
  · intro n i
    split
    case isFalse => simp
    rename_i hi
    intro _
    have hl := Real.log_nonpos (v.nonneg _) (hw n i)
    have hai : (2:ℝ) * (spot i).1 ≤ n := by
      dsimp [spot]
      exact_mod_cast (show 2*(i/2) ≤ n by omega)
    linarith [mul_le_mul_of_nonpos_left hai hb]
