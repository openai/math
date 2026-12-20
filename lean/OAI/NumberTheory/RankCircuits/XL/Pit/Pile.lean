module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Gem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module Finset

private lemma sum_dim_le {ι K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : ι → Submodule K V} (h : iSupIndep U) (s : Finset ι) :
    ∑ i ∈ s, finrank K (U i) ≤ finrank K V := by
  classical
  suffices ∑ i ∈ s, finrank K (U i) = finrank K ↥(s.sup U) from
    this.le.trans (Submodule.finrank_le _)
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sup_empty,finrank_bot]
  | @insert i s hi ih =>
    have dis : Disjoint (U i) (s.sup U) :=
      (h i).mono_right (Finset.sup_le fun j hj =>
        le_iSup₂ (f := fun j (_ : j ≠ i) => U j) j (by rintro rfl; exact hi hj))
    rw [sum_insert hi, sup_insert, ih, ← Submodule.finrank_sup_add_finrank_inf_eq,
      dis.eq_bot, finrank_bot, add_zero]

namespace Loop

lemma tail_inj (L : Loop p) :
    Set.InjOn (fun n => L.lamp ^ n) ↑(Ioc L.d L.cut) := by
  intro i hi j hj he
  have hi' := mem_Ioc.mp hi
  have hj' := mem_Ioc.mp hj
  have := L.cut_eq
  let a := L.d+1
  change L.lamp ^ i = L.lamp ^ j at he
  rw [← pow_sub_mul_pow _ (show a ≤ i from hi'.1),
    ← pow_sub_mul_pow _ (show a ≤ j from hj'.1)] at he
  have hne := L.lamp_prim.ne_zero L.ne
  have h := L.lamp_prim.pow_inj (by dsimp [a]; omega) (by dsimp [a]; omega)
    (mul_right_cancel₀ (pow_ne_zero _ hne) he)
  dsimp [a] at h
  omega

/-- Paying only for prime-to-p indices is no more expensive than paying for
the last e (each index ≤d can be charged to its p-multiple). -/
lemma tail_cost (L : Loop p) (c : ℕ → ℕ) (hc : ∀ n, c n ≤ c (n*p)) :
    ∑ n ∈ Ioc 0 L.cut with ¬(p : ℕ) ∣ n, c n ≤ ∑ n ∈ Ioc L.d L.cut, c n := by
  have h : ∑ n ∈ Ioc 0 L.d, c n ≤ ∑ n ∈ Ioc 0 L.cut with (p : ℕ) ∣ n, c n := by
    refine (sum_le_sum (fun n (_ : n ∈ Ioc 0 L.d) => hc n)).trans ?_
    rw [← sum_image (g := fun n => n * (p : ℕ))
      (fun _ _ _ _ e => mul_right_cancel₀ p.2.ne_zero e)]

    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨npos,le⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos npos p.2.pos, Nat.mul_le_mul_right _ le⟩,
      dvd_mul_left _ _⟩
  have he : ∑ n ∈ Ioc 0 L.d, c n + ∑ n ∈ Ioc L.d L.cut, c n = ∑ n ∈ Ioc 0 L.cut, c n := by
    rw [← sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (by rw [L.cut_eq]; omega)]
  have := sum_filter_add_sum_filter_not (Ioc 0 L.cut) (fun n => (p : ℕ) ∣ n) c
  omega

end Loop

namespace Dust
open Module

variable {M : Type} [AddCommGroup M] [Module (F p) M]

local notation "B" => M →ₗ[F p] F p

variable (D : Dust p M)

variable [Finite M]

lemma cost_total :
    ∑ n ∈ Ioc 0 D.L.cut with ¬(p : ℕ) ∣ n, D.cost n ≤ finrank (F p) M := by
  classical
  refine (D.L.tail_cost D.cost D.cost_frob).trans ?_
  have h := sum_dim_le (D.op (tau p)).eigenspaces_iSupIndep
    ((Ioc D.L.d D.L.cut).image (fun n => D.L.lamp ^ n))
  rw [sum_image D.L.tail_inj, finrank_linearMap_self, finrank_linearMap_self] at h
  exact h

def Bare (x : G p → M) : Prop := D.Fleck x ∧ ∀ g : D.L.H, x g = 0

omit [Finite M] in
lemma bare_terminal {x} (hx : D.Layer (D.L.Depth (D.L.cut+1)) x) : D.Bare x := by
  refine ⟨hx.1,fun g => (forall_dual_apply_eq_zero_iff (F p) _).mp (fun b => ?_)⟩
  apply congrFun (_ : D.ray x b = 0) g
  obtain ⟨r,hr,h⟩ := hx.2 b
  apply D.L.terminal
  refine ⟨r,hr,h.trans ?_⟩
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg D.L.q_pos.le _) D.L.q_lt.le

lemma pay_tail {m} (endgame : Thin p m (Subtype D.Bare)) {a} (ha : a ≤ D.L.cut) :
    Thin p ((∑ n ∈ Ioc a D.L.cut with ¬(p : ℕ) ∣ n, D.cost n) + m)
      (Subtype (D.Layer (D.L.Depth (a+1)))) := by
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [Ioc_self,filter_empty,sum_empty,zero_add]
    exact thin_sub endgame (fun _ => D.bare_terminal)
  | of_succ a ha ih =>
    have he : Ioc a D.L.cut = insert (a+1) (Ioc (a+1) D.L.cut) := by
      ext
      simp only [mem_Ioc,mem_insert]
      omega
    rw [he,filter_insert]
    by_cases hd : (p : ℕ) ∣ a+1
    · rw [ite_eq_right (not_not.mpr hd)]
      exact thin_sub ih (fun _ h => ⟨h.1,fun b => D.L.deeper_divisible (Nat.succ_pos _) hd (h.2 b)⟩)

    · rw [ite_eq_left hd, sum_insert (by simp), add_assoc]
      exact D.pay_gem hd ih

lemma pay_all {m n} (endgame : Thin p m (Subtype D.Bare))
    (top : Thin p n (Subtype D.Top)) :
    Thin p (n + (finrank (F p) M + m)) (Subtype D.Fleck) :=
  D.pay_entry top
    (thin_mono (D.pay_tail endgame (Nat.zero_le _)) (Nat.add_le_add_right D.cost_total _))

end Dust
end OAI.NumberTheory.RankCircuits.XL.Pit
