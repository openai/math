module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionRank
import OAI.NumberTheory.Transcendence.Modularity.Classicality.CriterionFree

import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Stabilization: finite detection of relations in the monomials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular
open scoped MatrixGroups

namespace Classicality
open EisensteinSeries CongruenceSubgroup

namespace Rigidity
open Filter

def pieces (f : Series) (d : ℕ) : Submodule ℂ Series :=
  Submodule.span ℂ {s | ∃ w : Word, w.deg ≤ d ∧ w.val f = s}

variable {f P Q : Series} {d e i n : ℕ}

lemma piece_val {w : Word} (h : w.deg ≤ d) : w.val f ∈ pieces f d :=
  Submodule.subset_span ⟨_, h, rfl⟩

lemma pieces_mono (h : d ≤ e) : pieces f d ≤ pieces f e :=
  Submodule.span_mono (by rintro _ ⟨w,hw,rfl⟩; exact ⟨_,hw.trans h,rfl⟩)

lemma pieces_mul (h : P ∈ pieces f d) (g : Q ∈ pieces f e) :
    P * Q ∈ pieces f (d+e) := by
  suffices pieces f d * pieces f e ≤ pieces f (d+e) from this (Submodule.mul_mem_mul h g)
  unfold pieces
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨w,hw,rfl⟩, _, ⟨v,hv,rfl⟩, rfl⟩
  exact ⟨w+v, by rw [Word.deg_add]; omega, Word.eval_add ..⟩

lemma pieces_pow (h : P ∈ pieces f d) (i : ℕ) : P^i ∈ pieces f (d*i) := by
  induction i with
  | zero =>
    rw [pow_zero, mul_zero]
    exact Submodule.subset_span ⟨0, le_rfl, Word.eval_zero ..⟩
  | succ i ih => rw [pow_succ, Nat.mul_succ]; exact pieces_mul ih h

def cut (n : ℕ) : Series →ₗ[ℂ] Fin n → ℂ :=
  LinearMap.pi fun i => PowerSeries.coeff i.val

lemma cut_zero : cut n P = 0 ↔ n ≤ P.order :=
  ⟨fun e => PowerSeries.le_order _ _ fun i hi => congrFun e ⟨i, by exact_mod_cast hi⟩,
   fun h => funext fun i => PowerSeries.coeff_of_lt_order _ ((by exact_mod_cast i.isLt :
     (i.val : ℕ∞) < n).trans_le h)⟩

variable {B s m : ℕ}

lemma SmallRank.pieces_lt (h : SmallRank B s f m) (hm : 1 ≤ m) :
    Module.finrank ℂ ((pieces f (8*m^19)).map (cut (m^512))) < m^64 := by
  have low := h (fun _ => 1) (fun i : Fin (m^512) => i.val)
    (fun w : Word.Limit (8*m^19) => w.val) (fun _ => .refl _)
    (fun _ => one_le_pow₀ hm) (fun i => i.isLt.le) (fun w => w.property)
  rw [Matrix.rank_eq_finrank_span_cols] at low
  refine lt_of_le_of_lt (Submodule.finrank_mono ?_) low
  rw [pieces, LinearMap.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  refine ⟨⟨w,hw⟩, ?_⟩
  ext n
  change (w.tag B f 1).coeff _ = _
  rw [Word.tag, flag_one]
  rfl

private lemma independentBlocks {I : Type} [Fintype I] {g : I → Series}
    (base : ∀ c : I → ℂ, (n : ℕ∞) ≤ (∑ j, c j • g j).order → ∀ j, c j = 0)
    (ord : P.order = n) (L : ℕ) (c : Fin L × I → ℂ)
    (h : ((n*L : ℕ) : ℕ∞) ≤ (∑ i : Fin L, P^i.val * ∑ j, c (i,j) • g j).order) :
    ∀ ij, c ij = 0 := by
  induction L with
  | zero => rintro ⟨i,j⟩; exact Fin.elim0 i
  | succ L ih =>
    rw [Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc,
      ← Finset.mul_sum] at h
    let T := ∑ i : Fin L, P^i.val * ∑ j, c (i.succ,j) • g j
    change _ ≤ ((∑ j, c (0,j) • g j) + P*T).order at h
    rw [Nat.mul_succ, add_comm _ n, Nat.cast_add] at h
    have h0 : ∀ j, c (0,j) = 0 := by
      apply base (fun j => c (0,j))
      have z := cut_zero.mpr ((le_self_add).trans h)
      rw [map_add, cut_zero.mpr (show (n : ℕ∞) ≤ (P*T).order by
        rw [PowerSeries.order_mul, ord]; exact le_self_add), add_zero] at z
      exact cut_zero.mp z
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add, PowerSeries.order_mul, ord,
      ENat.add_le_add_iff_left (ENat.natCast_ne_top n)] at h
    rintro ⟨i,j⟩
    exact Fin.cases (motive := fun i => c (i,j) = 0) (h0 j)
      (fun i => ih (fun ij => c (ij.1.succ,ij.2)) h (i,j)) i

private lemma blocks_lt {I : Type} [Fintype I] {g : I → Series}
    (base : ∀ c : I → ℂ, (n : ℕ∞) ≤ (∑ j, c j • g j).order → ∀ j, c j = 0)
    (hg : ∀ j, g j ∈ pieces f e) (hp : P ∈ pieces f d) (ord : P.order = n)
    (rank : SmallRank B s f m) (hm : 1 ≤ m) (L : ℕ)
    (bound : d * L + e ≤ 8*m^19) (deep : n*L ≤ m^512) :
    L * Fintype.card I < m^64 := by
  have li : LinearIndependent ℂ (fun ij : Fin L × I =>
      cut (m^512) (P^ij.1.val * g ij.2)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    simp only [← map_smul, ← map_sum, Fintype.sum_prod_type, cut_zero] at h
    refine independentBlocks base ord L c (le_trans (by exact_mod_cast deep :
      ((n*L : ℕ) : ℕ∞) ≤ ((m^512 : ℕ) : ℕ∞)) ?_)
    simpa only [Finset.mul_sum, ← smul_mul_assoc, mul_smul_comm] using h
  rw [← Fintype.card_fin L, ← Fintype.card_prod,
    linearIndependent_iff_card_eq_finrank_span.mp li, Set.finrank]
  refine lt_of_le_of_lt (Submodule.finrank_mono (Submodule.span_le.mpr ?_))
    (rank.pieces_lt hm)
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨_, pieces_mono ((Nat.add_le_add_right (Nat.mul_le_mul_left _ i.isLt.le) _).trans bound)
    (pieces_mul (pieces_pow hp _) (hg j)), rfl⟩

private lemma gap (rank : ∀ᶠ M in atTop, SmallRank B s f M) :
    ∀ᶠ M : ℕ in atTop,
      ∀ P ∈ pieces f (4*M^11), ∀ n : ℕ, M^200 ≤ n → n ≤ M^400 → P.order ≠ n := by
  obtain ⟨C,hC⟩ := background_free
  filter_upwards [rank, eventually_ge_atTop 2, eventually_gt_atTop (C*19^8)]
    with M rk hm hc P hp n hlo hhi he
  have m1 : 1 ≤ M := by omega
  let I := Fin (M^19) × Fin (M^19) × Fin (M^19)
  let W (i : I) : Word := ⟨i.1,i.2.1,i.2.2,0⟩
  have inj : Function.Injective W := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩
    simp [I, W, Fin.ext_iff]
  have deg (i : I) : (W i).deg ≤ 3*M^19 := by
    simp only [W, Word.deg]; omega
  have wt (i : I) : (W i).wt 0 ≤ 18*M^19 := by
    simp only [W, Word.wt]; omega
  have strong : C*(18*M^19 + 1)^8 < n := calc
    _ ≤ C*(19*M^19)^8 := by have := one_le_pow₀ m1 (n := 19); gcongr; omega
    _ = (C*19^8) * M^152 := by ring
    _ < M * M^152 := Nat.mul_lt_mul_of_pos_right hc (pow_pos m1 _)
    _ ≤ _ := by rw [← pow_succ']; exact (Nat.pow_le_pow_right m1 (by decide)).trans hlo
  have card : M^64 ≤ M^8 * Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    apply Nat.pow_le_pow_right m1
    decide
  refine card.not_gt (blocks_lt (fun c h => hC W inj (fun _ => rfl) _ wt f c ?_)
    (fun j => piece_val (deg j)) hp he rk m1 _ ?_ ?_)
  · intro k hk
    exact PowerSeries.coeff_of_lt_order _ (lt_of_lt_of_le
      (by exact_mod_cast (lt_of_le_of_lt hk strong) : (k : ℕ∞) < n) h)
  · rw [mul_assoc, ← pow_add, show (11 : ℕ) + 8 = 19 from rfl]
    omega
  · refine (Nat.mul_le_mul_right _ hhi).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right m1
    decide

theorem stable (rank : ∀ᶠ M in atTop, SmallRank B s f M) :
    ∀ᶠ m : ℕ in atTop, ∀ P ∈ pieces f (4*m^19), cut (m^512) P = 0 → P = 0 := by
  obtain ⟨r,h⟩ := eventually_atTop.1 (gap rank)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop r] with m hm hr P hp hc
  by_contra hne
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (mt PowerSeries.order_eq_top.mp hne)
  rw [cut_zero, ← hn, Nat.cast_le] at hc
  have bridge : ∃ M : ℕ, M^200 ≤ n ∧ n < (M+1)^200 :=
    ⟨Nat.nthRoot 200 n, Nat.pow_nthRoot_le_iff.mpr (.inl (by decide)),
      Nat.lt_pow_nthRoot_add_one (by decide) _⟩
  obtain ⟨M,low,high⟩ := bridge
  have m1 : 1 ≤ m := by omega
  have ll : (m ^ 2) ^ 200 ≤ m ^ 512 := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right m1
    decide
  have bm : m^2 ≤ M := Nat.le_of_lt_succ
    (lt_of_pow_lt_pow_left' 200 (lt_of_le_of_lt (ll.trans hc) high))
  have lm : m ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans bm
  refine h M (hr.trans lm) P (pieces_mono ?_ hp) n low ?_ hn.symm
  · refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_left bm 11))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right m1 (by decide)
  · rw [show (400 : ℕ) = 2 * 200 from rfl, pow_mul]
    refine high.le.trans (Nat.pow_le_pow_left ?_ _)
    rw [sq]
    exact le_trans (by omega) (Nat.mul_le_mul_right M (hm.trans lm))

end Rigidity
end Classicality
end OAI.NumberTheory.Transcendence.Modularity
