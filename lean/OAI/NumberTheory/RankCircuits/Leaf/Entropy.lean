module

public import OAI.NumberTheory.RankCircuits.Leaf.RV

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Leaf

open scoped BigOperators Classical
open Finset

variable {P A B C I : Type*}

section ProbEntropy

namespace Prob

theorem entropy_nonneg (p : Prob A) : 0 ≤ p.entropy :=
  p.le_avg (fun x =>
    neg_nonneg.mpr (Real.log_nonpos (p.mass_nonneg x) (p.mass_le_one x)))

variable [Finite A]

theorem entropy_map_le (p : Prob A) (f : A → B) :
    (p.map f).entropy ≤ p.entropy := by
  rw [entropy, entropy, avg_map]
  exact p.avg_mono_support fun x hx =>
    neg_le_neg (Real.log_le_log hx (p.mass_map_ge f x))

/-- Gibbs inequality. -/
theorem entropy_le_cross (p q : Prob A)
    (h : ∀ x, 0 < p.mass x → 0 < q.mass x) :
    p.entropy ≤ p.avg (fun x => -Real.log (q.mass x)) := by
  let := Fintype.ofFinite A
  have key (x : A) :
      p.mass x * -Real.log (p.mass x) ≤
      p.mass x * -Real.log (q.mass x) + (q.mass x - p.mass x) := by
    rcases (p.mass_nonneg x).eq_or_lt with h0|hx
    · simpa [← h0] using q.mass_nonneg x
    have t := Real.log_le_sub_one_of_pos (div_pos (h x hx) hx)
    rw [Real.log_div (h x hx).ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at t
    linarith only [t]
  have sum := sum_le_sum (fun x (_ : x ∈ univ) => key x)
  simpa only [entropy, avg_eq_sum, sum_add_distrib, sum_sub_distrib, sum_mass,
    sub_self, add_zero] using sum

theorem entropy_le_log_card (p : Prob A) : p.entropy ≤ Real.log (Nat.card A) := by
  let := p.nonempty
  simpa [Real.log_inv] using p.entropy_le_cross (unif A)
    (fun x _ => by rw [mass_unif]; exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos))

variable [Finite B]

omit [Finite A] [Finite B] in
private lemma marg_pos (p : Prob (A × B)) (z : A × B) (hz : 0 < p.mass z) :
    0 < (p.map Prod.fst).mass z.1 ∧ 0 < (p.map Prod.snd).mass z.2 :=
  ⟨hz.trans_le (p.mass_map_ge ..), hz.trans_le (p.mass_map_ge ..)⟩

private lemma marg (p : Prob (A × B)) :
    (p.map Prod.fst).entropy + (p.map Prod.snd).entropy =
    p.avg (fun z => -Real.log (((p.map Prod.fst).prod (p.map Prod.snd)).mass z)) := by
  rw [entropy, entropy, avg_map, avg_map, ← avg_add]
  refine le_antisymm (p.avg_mono_support (fun z hz => ?_)) (p.avg_mono_support (fun z hz => ?_)) <;>
    rw [mass_prod, Real.log_mul (marg_pos p z hz).1.ne' (marg_pos p z hz).2.ne', neg_add]

theorem entropy_subadd (p : Prob (A × B)) :
    p.entropy ≤ (p.map Prod.fst).entropy + (p.map Prod.snd).entropy := by
  rw [marg]
  exact p.entropy_le_cross _ fun z hz => by
    rw [mass_prod]
    exact mul_pos (marg_pos p z hz).1 (marg_pos p z hz).2

theorem entropy_prod (p : Prob A) (q : Prob B) :
    (p.prod q).entropy = p.entropy + q.entropy := by
  have h := marg (p.prod q)
  rw [map_fst, map_snd] at h
  exact h.symm

end Prob

theorem entropy_unif (A : Type*) [Finite A] [Nonempty A] :
    (unif A).entropy = Real.log (Nat.card A) := by
  simp [Prob.entropy, Real.log_inv]

end ProbEntropy

variable [Finite P] [Nonempty P]

theorem H_nonneg (X : P → A) : 0 ≤ H X := Prob.entropy_nonneg _

theorem H_le_log_card [Finite A] (X : P → A) :
    H X ≤ Real.log (Nat.card A) := Prob.entropy_le_log_card _

theorem Factors.H_le {X : P → A} {Y : P → B} (h : Factors X Y) :
    H X ≤ H Y := by
  rw [H, H, Prob.entropy, Prob.entropy, law, law, Prob.avg_map, Prob.avg_map]
  refine (unif P).avg_mono_support fun p hp => neg_le_neg
    (Real.log_le_log (hp.trans_le ((unif P).mass_map_ge Y p)) ?_)
  rw [Prob.mass_map, Prob.mass_map]
  exact (unif P).event_mono (fun _ e => h e)

theorem Same.H_eq {X : P → A} {Y : P → B} (h : Same X Y) :
    H X = H Y := le_antisymm h.1.H_le h.2.H_le

theorem H_of_subsingleton [Subsingleton A] (X : P → A) : H X = 0 := by
  have : Nonempty A := Nonempty.map X inferInstance
  exact le_antisymm (by simpa using H_le_log_card X) (H_nonneg X)

theorem Uniform.H_eq [Finite A] [Nonempty A] {X : P → A} (h : Uniform X) :
    H X = Real.log (Nat.card A) := (congrArg Prob.entropy h).trans (entropy_unif A)

theorem Uniform.H_comp [Finite A] [Nonempty A] {X : P → A} (h : Uniform X)
    (f : A → B) : H (fun p => f (X p)) = H f :=
  congrArg Prob.entropy (h.map f)

private def shrink (X : P → A) (p : P) : Set.range X := ⟨X p, p, rfl⟩

omit [Finite P] [Nonempty P] in
private lemma same_shrink (X : P → A) : Same X (shrink X) :=
  ⟨fun _ _ h => congrArg Subtype.val h, fun _ _ h => Subtype.ext h⟩

omit [Finite P] [Nonempty P] in
private lemma same_pair (X : P → A) (Y : P → B) :
    Same (fun p => (X p, Y p)) (fun p => (shrink X p, shrink Y p)) :=
  ⟨fun _ _ h => Prod.ext ((same_shrink X).1 (congrArg Prod.fst h))
    ((same_shrink Y).1 (congrArg Prod.snd h)),
   fun _ _ h => Prod.ext ((same_shrink X).2 (congrArg Prod.fst h))
    ((same_shrink Y).2 (congrArg Prod.snd h))⟩

theorem H_pair_le (X : P → A) (Y : P → B) :
    H (fun p => (X p, Y p)) ≤ H X + H Y := by
  rw [(same_shrink X).H_eq, (same_shrink Y).H_eq, (same_pair X Y).H_eq]
  exact Prob.entropy_subadd (law (fun p => (shrink X p, shrink Y p)))

theorem Indep.H_pair {X : P → A} {Y : P → B} (h : Indep X Y) :
    H (fun p => (X p, Y p)) = H X + H Y := by
  rw [(same_shrink X).H_eq, (same_shrink Y).H_eq, (same_pair X Y).H_eq]
  exact (congrArg Prob.entropy (h.of (same_shrink X).2 (same_shrink Y).2)).trans
    (Prob.entropy_prod ..)

section Family

variable {T : I → Type*} (X : ∀ i, P → T i)

omit [Finite P] [Nonempty P] in
private lemma same_insert (s : Set I) (i : I) :
    Same (join X (insert i s)) (fun p => (X i p, join X s p)) := by
  constructor
  · intro a b h; funext ⟨j,hj⟩
    rcases hj with rfl|hj
    · exact congrArg Prod.fst h
    exact congrFun (congrArg Prod.snd h) ⟨j,hj⟩
  · intro a b h
    exact Prod.ext (congrFun h ⟨i,Set.mem_insert ..⟩)
      (funext fun j => congrFun h ⟨j,.inr j.property⟩)

theorem H_join_le (s : Finset I) : H (join X s) ≤ ∑ i ∈ s, H (X i) := by
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, H_of_subsingleton, sum_empty]
  | insert i s hi ih =>
    rw [coe_insert, sum_insert hi, (same_insert ..).H_eq]
    exact (H_pair_le ..).trans (add_le_add le_rfl ih)

theorem Mutual.H_join {X : ∀ i, P → T i} (h : Mutual X) (s : Finset I) :
    H (join X s) = ∑ i ∈ s, H (X i) := by
  induction s using Finset.induction_on with
  | empty => rw [coe_empty, H_of_subsingleton, sum_empty]
  | insert i s hi ih =>
    rw [coe_insert, sum_insert hi, (same_insert ..).H_eq, ← ih]
    apply Indep.H_pair
    exact (h s).symm.of (fun _ _ e => congrFun e ⟨i,hi⟩) (Factors.refl _)

variable [Fintype I]

omit [Finite P] [Nonempty P] in
private lemma same_univ :
    Same (fun p i => X i p) (join X (univ : Finset I)) :=
  ⟨fun _ _ e => funext fun i => congrFun e ⟨i, mem_univ _⟩,
   fun _ _ e => funext fun i => congrFun e i.1⟩

theorem H_pi_le : H (fun p i => X i p) ≤ ∑ i, H (X i) := by
  rw [(same_univ X).H_eq]
  exact H_join_le ..

theorem Mutual.H_pi {X : ∀ i, P → T i} (h : Mutual X) :
    H (fun p i => X i p) = ∑ i, H (X i) := by
  rw [(same_univ X).H_eq]
  exact h.H_join _

end Family

theorem uniform_coordinate {T : I → Type*} [Finite I]
    [∀ i, Finite (T i)] [∀ i, Nonempty (T i)] (i : I) :
    Uniform (fun p : ∀ i, T i => p i) :=
  (Uniform.equiv (Equiv.piSplitAt i T)).comp Uniform.fst

theorem H_iid (X : P → A) (I : Type*) [Fintype I] :
    H (fun p : I → P => fun i => X (p i)) = Fintype.card I * H X := by
  have h : Mutual (fun i (p : I → P) => X (p i)) :=
    Mutual.pi.of (fun _ _ _ => congrArg X)
  rw [h.H_pi]
  simp_rw [fun i => (uniform_coordinate (T := fun _ => P) (I := I) i).H_comp X]
  simp

end OAI.NumberTheory.RankCircuits.Leaf
