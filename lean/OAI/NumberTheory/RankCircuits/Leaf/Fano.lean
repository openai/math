module

public import OAI.NumberTheory.RankCircuits.Leaf.Channel
public import OAI.NumberTheory.RankCircuits.Leaf.Entropy

/-! Finite entropy and TV sensitivity. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Leaf
open scoped Classical

variable {P A B : Type}

namespace Prob
open Real

/-- Unnormalized Gibbs inequality. -/
theorem code_bound [Fintype A] (p : Prob A) (c : A → ℝ)
    (h : ∀ a, 0 ≤ c a) (s : ∀ a, 0 < p.mass a → 0 < c a) :
    p.entropy ≤ p.avg (fun a => -log (c a)) + ((∑ a, c a) - 1) := by
  have k a : p.mass a * -log (p.mass a) ≤ p.mass a * -log (c a) + (c a - p.mass a) := by
    rcases (p.mass_nonneg a).eq_or_lt with z|b
    · simpa [← z] using h a
    have u := log_le_sub_one_of_pos (div_pos (s a b) b)
    rw [log_div (s a b).ne' b.ne',le_sub_iff_add_le,le_div_iff₀ b] at u
    linarith
  simpa only [entropy,avg_eq_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_mass]
    using Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => k a)

private theorem spike {x : ℝ} (h : 0 ≤ x) : -x*log x + x ≤ 2*√x := by
  rcases h.eq_or_lt with z|p
  · simp [← z]
  have u := log_le_sub_one_of_pos (show 0 < √x / x by positivity)
  rw [log_div (by positivity) p.ne',log_sqrt p.le,le_sub_iff_add_le,le_div_iff₀ p] at u
  linarith


theorem sparse_entropy [Finite A] [Nonempty A] (p : Prob (Option A)) {x : ℝ}
    (r : p.event (· ≠ none) = x) :
    p.entropy ≤ log (Nat.card A) * x + 2*√x := by
  have xn : 0 ≤ x := r ▸ event_nonneg ..
  have n : 0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  let := Fintype.ofFinite A
  let c := fun z : Option A => if z ≠ none then x / Nat.card A else 1
  have bound := p.code_bound c (fun z => by unfold c; split <;> positivity) (by
    intro z pz
    unfold c
    split
    · rename_i h
      exact div_pos (pz.trans_le (r ▸ p.event_mono fun w e => e.symm ▸ h)) n
    · norm_num)
  have sum : (∑ z, c z)-1 = x := by
    rw [Fintype.sum_option]
    simp [c,← Nat.card_eq_fintype_card,mul_div_cancel₀ _ n.ne']
  have g : p.avg (fun z => -log (c z)) = x * -log (x / Nat.card A) := by
    conv_rhs => lhs; rw [← r]
    rw [event_eq,p.avg_mul]
    exact p.avg_congr fun z => by unfold c; split <;> simp
  refine bound.trans ?_
  rw [sum,g]
  by_cases z : x = 0
  · simp [z]
  rw [log_div z n.ne']
  linarith only [spike xn]


theorem unif_event_lt [Finite A] [Nonempty A] {s t : A → Prop}
    (h : ∀ x, s x → t x) (w : A) (i : ¬ s w) (j : t w) :
    (unif A).event s < (unif A).event t := by
  let := Fintype.ofFinite A
  have n (a : A) : 0 < (unif A).mass a := by
    rw [mass_unif]; exact inv_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)
  rw [event_eq,event_eq,avg_eq_sum,avg_eq_sum]
  refine Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (n x).le)
    ⟨w,Finset.mem_univ _,?_⟩
  · split
    · rename_i k; rw [ite_eq_left (h x k)]
    · split <;> norm_num
  · simpa [i,j] using n w

end Prob

variable [Finite P] [Nonempty P]
open Real

def miss (X Y : P → B) := (unif P).event fun p => X p ≠ Y p

theorem miss_comm (X Y : P → B) : miss X Y = miss Y X :=
  congrArg (unif P).event (funext fun _ => propext ne_comm)

theorem miss_nonneg (X Y : P → B) : 0 ≤ miss X Y := Prob.event_nonneg ..

theorem miss_le (X Y : P → B) : miss X Y ≤ 1 := Prob.event_le_one ..

theorem sparse_H [Finite B] [Nonempty B] (X : P → Option B) {x : ℝ}
    (r : (unif P).event (fun p => X p ≠ none) ≤ x) :
    H X ≤ log (Nat.card B) * x + 2*√x := by
  refine ((law X).sparse_entropy ((unif P).event_map ..)).trans ?_
  have n : 0 ≤ log (Nat.card B) := log_nonneg (by exact_mod_cast Nat.card_pos)
  gcongr


theorem Fano [Finite B] (X : P → A) (Y : P → B) (f : A → B) {x : ℝ}
    (r : miss (fun p => f (X p)) Y ≤ x) :
    H (fun p => (X p,Y p)) ≤ H X + (log (Nat.card B) * x + 2*√x) := by
  have : Nonempty B := Nonempty.map Y inferInstance
  let hint p := if f (X p) = Y p then none else some (Y p)
  have d : Factors (fun p => (X p,Y p)) (fun p => (X p,hint p)) := by
    intro p q e
    obtain ⟨e,h⟩ := Prod.mk.inj e
    unfold hint at h; rw [e] at h
    split_ifs at h <;> grind
  refine d.H_le.trans ((H_pair_le _ _).trans (add_le_add le_rfl (sparse_H _ ?_)))
  exact le_trans ((unif P).event_mono fun p h e => h (ite_eq_left e)) r

theorem miss_twin [Finite B] (X Y : P → B) {x : ℝ} (r : miss X Y ≤ x) :
    H (fun p => (X p,Y p)) ≤ H X + (log (Nat.card B) * x + 2*√x) ∧
    H (fun p => (X p,Y p)) ≤ H Y + (log (Nat.card B) * x + 2*√x) := by
  have h : Factors (fun p => (X p,Y p)) (fun p => (Y p,X p)) :=
    fun _ _ => congrArg Prod.swap
  rw [miss_comm] at r
  exact ⟨Fano X Y id ((miss_comm X Y).trans_le r), h.H_le.trans (Fano Y X id r)⟩


theorem tv_couple [Finite B] (X Y : P → B) :
    ∃ Z, law Z = law Y ∧ miss X Z ≤ (law X).tv (law Y) := by
  have : Nonempty {Z // law Z = law Y} := ⟨Y,rfl⟩
  obtain ⟨⟨Z,e⟩,k⟩ := Finite.exists_min (fun w : {Z // law Z = law Y} => miss X w.val)
  refine ⟨Z,e,?_⟩
  let s b := ∃ p, X p = b ∧ X p ≠ Z p
  have nz q (h : X q ≠ Z q) : ¬ s (Z q) := by
    rintro ⟨p,g,t⟩
    let f := Equiv.swap p q
    have l := k ⟨fun p => Z (f p),((Uniform.equiv f).map Z).trans e⟩
    refine l.not_gt (Prob.unif_event_lt ?_ p ?_ t)
    · intro w u
      by_cases a : w = p
      · exact a.symm ▸ t
      by_cases b : w = q
      · exact b.symm ▸ h
      change X w ≠ Z (f w) at u
      rw [show f w = w from Equiv.swap_apply_of_ne_of_ne a b] at u
      exact u
    · simp [f,g]
  rw [← e]
  apply le_trans _ ((law X).event_le (law Z) s)
  rw [miss,law,law,Prob.event_map,Prob.event_map, Prob.event_eq, Prob.event_eq, Prob.event_eq,
    ← Prob.avg_sub]
  apply Prob.avg_mono
  intro p
  split
  · rename_i h; rw [ite_eq_left (show s (X p) from ⟨p,rfl,h⟩),ite_eq_right (nz p h),sub_zero]
  · rename_i h; rw [not_ne_iff.mp h,sub_self]

end OAI.NumberTheory.RankCircuits.Leaf
