module

public import Mathlib.Analysis.Complex.Circle
public import OAI.NumberTheory.RankCircuits.XL.Seed.Leaf
public import OAI.NumberTheory.RankCircuits.XL.Seed.Effective
public import OAI.NumberTheory.RankCircuits.XL.Seed.Primary

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Prime paint: echo of an ideal ray character. -/

open DirSeries Filter
open scoped Topology ComplexConjugate


abbrev Phase := Additive Circle

def glow (z : Phase) : ℂ := z.toMul

lemma glow_injective : Function.Injective glow := fun _ _ h ↦ Subtype.ext h

@[simp] lemma glow_zero : glow 0 = 1 := rfl
lemma glow_add (x y : Phase) : glow (x+y) = glow x * glow y := rfl
lemma glow_neg (x : Phase) : glow (-x) = conj (glow x) := Circle.coe_inv_eq_conj _
lemma glow_sub (x y : Phase) : glow (x-y) = glow x / glow y := by simp [glow]
lemma glow_nsmul (n : ℕ) (x : Phase) : glow (n • x) = glow x ^ n := by simp [glow]
lemma glow_zsmul (n : ℤ) (x : Phase) : glow (n • x) = glow x ^ n := by simp [glow]

@[simp] lemma norm_glow (x : Phase) : ‖glow x‖ = 1 := by simp [glow]
lemma glow_ne (x : Phase) : glow x ≠ 0 := by simp [glow]
@[simp] lemma glow_eq_one {x : Phase} : glow x = 1 ↔ x = 0 := by
  rw [← glow_zero, glow_injective.eq_iff]

abbrev Tint (K : Type) [Field K] := D K →+ Phase

namespace Paint

variable {K : Type} [Field K]
variable (t : Finset (V K)) (χ : Tint K)

/-- Weight extended by zero off the coprime divisors; no sign condition on `J`. -/
def val (J : D K) := if Away t J then glow (χ J) else 0

lemma norm_val_le (J : D K) : ‖val t χ J‖ ≤ 1 := by unfold val; split <;> simp

@[simp] lemma val_zero : val t χ 0 = 1 := by simp [val,Away.zero]

lemma val_conj (J : D K) : val t (-χ) J = conj (val t χ J) := by
  unfold val; split <;> simp [glow_neg]

lemma away_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    Away t (I+J) ↔ Away t I ∧ Away t J := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.1.add h.2⟩
  have e := fun v hv ↦ (add_eq_zero_iff_of_nonneg (hi v) (hj v)).mp (h v hv)
  exact ⟨fun v hv ↦ (e v hv).1,fun v hv ↦ (e v hv).2⟩

lemma val_add {I J : D K} (hi : 0 ≤ I) (hj : 0 ≤ J) :
    val t χ (I+J) = val t χ I * val t χ J := by
  by_cases h : Away t I <;> simp [val,away_add t hi hj,h,glow_add]

lemma val_atom (v : V K) :
    val t χ v.atom = if v ∈ t then 0 else glow (χ v.atom) := by
  unfold val
  split
  next a =>
    rw [ite_eq_right]
    intro hv
    simpa [V.atom_apply] using a v hv
  next a => rw [ite_eq_left (by_contra fun hv ↦ a (Away.atom hv))]

variable [NumberField K]

def leaf (v : V K) : Leaf :=
  ⟨v.p,v.f,v.f_pos,val t χ v.atom,norm_val_le ..⟩

lemma leaf_n (v : V K) : (leaf t χ v).n = v.q := v.q_eq.symm

lemma leaf_apply (v : V K) (q : PP) :
    (leaf t χ v).echo q = if q.p = v.p ∧ v.f ∣ q.k then
      v.f * val t χ v.atom ^ (q.k / v.f) else 0 := rfl

lemma leaf_zero {v : V K} (hv : v ∈ t) : (leaf t χ v).echo = 0 :=
  Leaf.echo_zero _ (show val _ _ _ = _ by rw [val_atom,ite_eq_left hv])

def pulse (q : PP) := ∑ v ∈ above K q.p, (leaf t χ v).echo q

lemma pulse_bound (q : PP) : ‖pulse t χ q‖ ≤ deg K :=
  (norm_sum_le ..).trans ((Finset.sum_le_sum
    (fun v _ ↦ (show ‖(leaf t χ v).echo q‖ ≤ (v.f : ℝ) from Leaf.wtAt_bound ..))).trans
      (by exact_mod_cast degree_bound K q.p))

def echo : Echo := ⟨pulse t χ,_,Nat.cast_nonneg _,pulse_bound t χ⟩

lemma echo_apply (q : PP) : echo t χ q = ∑ v ∈ above K q.p, (leaf t χ v).echo q := rfl

lemma echo_part (p : Nat.Primes) :
    Echo.part p (echo t χ) = ∑ v ∈ above K p, (leaf t χ v).echo := by
  ext q
  rw [Echo.part_apply,Echo.sum_apply]
  split
  · subst p; rfl
  · exact (Finset.sum_eq_zero (fun v hv ↦ by
      rw [leaf_apply,ite_eq_right]; rw [mem_above.mp hv]; exact fun h ↦ ‹q.p ≠ p› h.1)).symm

lemma echo_bar : echo t (-χ) = (echo t χ).bar := by
  ext q
  rw [echo_apply,Echo.bar_apply,echo_apply,map_sum]
  refine Finset.sum_congr rfl (fun v hv ↦ ?_)
  rw [leaf_apply,leaf_apply,val_conj]
  split <;> simp

lemma echo_congr (η : Tint K) (h : ∀ v ∉ t, χ v.atom = η v.atom) :
    echo t χ = echo t η := by
  ext q
  rw [echo_apply,echo_apply]
  refine Finset.sum_congr rfl (fun v _ ↦ ?_)
  rw [leaf_apply,leaf_apply,val_atom,val_atom]
  by_cases hv : v ∈ t <;> simp [hv,h]

lemma spark (h : Smooth t χ) {J : D K} (a : Away t J) : Spark (glow (χ J)) := by
  have := h.toImage_quot.finite
  let := Fintype.ofFinite (awayImage t χ)
  have e : Nat.card (awayImage t χ) • toImage t χ J = 0 := by
    rw [Nat.card_eq_fintype_card,card_nsmul_eq_zero]
  refine ⟨Nat.card (awayImage t χ),Nat.card_pos,?_⟩
  rw [← glow_nsmul,glow_eq_one, ← a.toImage_val]
  exact congrArg Subtype.val e

lemma organic (h : Smooth t χ) : echo t χ ∈ Echo.organic := by
  intro p
  rw [echo_part]
  apply sum_mem
  intro v _
  by_cases hv : v ∈ t
  · rw [leaf_zero _ _ hv]
    exact zero_mem _
  apply Echo.leaf_finite
  change Spark (val _ _ _)
  rw [val_atom,ite_eq_right hv]
  exact spark _ _ h (Away.atom hv)

lemma leaf_insert (v w : V K) (ne : w ≠ v) :
    (leaf (insert v t) χ w).echo = (leaf t χ w).echo := by
  ext q
  simp [leaf_apply,val_atom,ne]

lemma echo_insert (v : V K) :
    echo (insert v t) χ = echo t χ - (leaf t χ v).echo := by
  ext q
  rw [Echo.sub_apply, eq_sub_iff_add_eq, add_comm,eq_comm, ← sub_eq_iff_eq_add]
  have one (w : V K) :
      (leaf t χ w).echo q - (leaf (insert v t) χ w).echo q =
        if w = v then (leaf t χ v).echo q else 0 := by
    split
    · subst w; rw [leaf_zero _ _ (Finset.mem_insert_self ..), Echo.zero_apply,sub_zero]
    · rw [leaf_insert _ _ _ _ ‹_›,sub_self]
  rw [echo_apply,echo_apply, ← Finset.sum_sub_distrib]
  simp_rw [one]
  simp only [Finset.sum_ite_eq',mem_above]
  split
  · rfl
  rw [leaf_apply,ite_eq_right]
  exact fun h ↦ ‹v.p ≠ q.p› h.1.symm

def count (n : ℕ) := ∑ J ∈ D.shelf K n, val t χ J

lemma count_insert (v : V K) (n : ℕ) :
    count (insert v t) χ n = count t χ n - (leaf t χ v).u * pushCoeff v.q (count t χ) n := by
  rw [eq_sub_iff_add_eq, add_comm,eq_comm, ← sub_eq_iff_eq_add,
    count,count,← Finset.sum_sub_distrib]
  have step (J : D K) (h : 0 ≤ J) :
      val t χ J - val (insert v t) χ J = if v.atom ≤ J then val t χ J else 0 := by
    have e : Away (insert v t) J ↔ J v = 0 ∧ Away t J := by simp [Away]
    rw [v.atom_le h]
    have : 0 ≤ J v := h v
    rcases this.eq_or_lt with hv|hv
    · simp [val,e,← hv]
    · rw [ite_eq_left (show 1 ≤ J v from hv)]
      simp [val,e,hv.ne']
  rw [Finset.sum_congr rfl (fun J hj ↦ step J (D.mem_shelf.mp hj).1),
    ← Finset.sum_filter]
  by_cases d : v.q ∣ n
  · rw [pushCoeff,ite_eq_left d,count, Finset.mul_sum]
    refine (Finset.sum_bij (fun J _ ↦ v.atom + J) ?_ ?_ ?_ ?_).symm
    · intro J h
      obtain ⟨hj,e⟩ := D.mem_shelf.mp h
      rw [Finset.mem_filter,D.mem_shelf,D.size_add v.atom_nn hj,D.size_atom,e,Nat.mul_div_cancel' d]
      exact ⟨⟨add_nonneg v.atom_nn hj,rfl⟩,le_add_of_nonneg_right hj⟩
    · exact fun _ _ _ _ ↦ add_left_cancel
    · intro I hi
      rw [Finset.mem_filter,D.mem_shelf] at hi
      have h := sub_nonneg.mpr hi.2
      have e := D.size_add v.atom_nn h
      rw [D.size_atom,add_sub_cancel,hi.1.2] at e
      exact ⟨_,D.mem_shelf.mpr ⟨h,by rw [e,Nat.mul_div_cancel_left _ v.q_pos]⟩,
        add_sub_cancel ..⟩
    · exact fun J h ↦ (val_add t χ v.atom_nn (D.mem_shelf.mp h).1).symm
  rw [pushCoeff,ite_eq_right d,mul_zero]
  apply Finset.sum_eq_zero
  intro I hi
  rw [Finset.mem_filter,D.mem_shelf] at hi
  have := D.size_dvd v.atom_nn hi.2
  rw [D.size_atom,hi.1.2] at this
  exact (d this).elim

lemma coeff (n : ℕ) : (echo t χ).coeff n = count t χ n := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [count]
    by_cases o : n = 1
    · subst n; simp [count]
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd o
    let l : Nat.Primes := ⟨p,hp⟩
    let P (u : Finset (V K)) := (echo u χ).coeff n = count u χ n
    have ins (u) (v) : P (insert v u) → P u := by
      unfold P
      have push : pushCoeff v.q (echo u χ).coeff n = pushCoeff v.q (count u χ) n := by
        rw [pushCoeff,pushCoeff,ih _ (Nat.div_lt_self hn v.one_lt_q)]
      rw [echo_insert,Leaf.coeff_sub,count_insert,leaf_n,push]
      exact sub_left_inj.mp
    have more (s : Finset (V K)) : P (s ∪ t) → P t := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert v s _ hs => rw [Finset.insert_union]; exact hs ∘ ins _ _
    apply more (above K l)
    unfold P
    rw [Echo.coeff_fade _ l _ d]
    · refine (Finset.sum_eq_zero (fun I hi ↦ ?_)).symm
      apply ite_eq_right
      rw [D.mem_shelf] at hi
      exact fun a ↦ D.no_dvd hi.1 (a.mono Finset.subset_union_left) (hi.2.symm ▸ d)
    · intro q e
      rw [echo_apply,e]
      apply Finset.sum_eq_zero
      intro v hv
      rw [leaf_zero _ _ (Finset.mem_union_left _ hv)]
      rfl

def ink (J : D K) := if 0 ≤ J then val t χ J else 0

private lemma card_coeff (n : ℕ) :
    (echo ∅ (0 : Tint K)).coeff n = (D.shelf K n).card := by
  rw [coeff,count]
  simp [val,Away.empty]

lemma hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun J : D K ↦ ink t χ J * Complex.exp (-s * Real.log J.norm))
      ((echo t χ).L s) := by
  let f (x : Σ n, D.shelf K n) := val t χ x.2 * wt s x.1
  have normSum : Summable (fun x : Σ n, D.shelf K n ↦ ‖wt s x.1‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    apply ((echo ∅ (0 : Tint K)).hasSum hs).summable.norm.congr
    intro n
    rw [norm_mul,card_coeff]
    simp
  have sum : Summable f := normSum.of_norm_bounded fun x ↦ by
    unfold f
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_val_le ..)
  have total : HasSum f ((echo t χ).L s) := by
    apply ((echo t χ).hasSum hs).sigma_of_hasSum _ sum
    intro n
    rw [coeff,count,← Finset.sum_attach,Finset.sum_mul]
    exact hasSum_fintype _
  let i (x : Σ n, D.shelf K n) := x.2.val
  have inj : Function.Injective i := by
    rintro ⟨_,I,h⟩ ⟨_,J,j⟩ (e : I = J)
    subst J
    obtain ⟨_,rfl⟩ := D.mem_shelf.mp h
    obtain ⟨_,rfl⟩ := D.mem_shelf.mp j
    rfl
  rw [← inj.hasSum_iff]
  · apply total.congr_fun
    rintro ⟨n,I,h⟩
    obtain ⟨hi,rfl⟩ := D.mem_shelf.mp h
    simp [f,i,ink,hi,wt, ← D.cast_size hi]
  · intro I h
    have ne : ¬0 ≤ I := fun hi ↦ h ⟨⟨_,I,D.mem_shelf.mpr ⟨hi,rfl⟩⟩,rfl⟩
    rw [ink,ite_eq_right ne,zero_mul]

end Paint
