module
public import OAI.NumberTheory.RankCircuits.EC.Addition
public import OAI.NumberTheory.RankCircuits.EC.RR

/-!
# Weierstrass sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

open Filter Function Module

def weights (d : ℕ) : Finset ℕ := (Finset.range (d+1)).erase 1

lemma mem_weights {d i} : i ∈ weights d ↔ i ≤ d ∧ i ≠ 1 := by
  simp [weights,and_comm]

lemma card_weights {d} (hd : 0 < d) : (weights d).card = d := by
  rw [weights,Finset.card_erase_of_mem (by simpa),Finset.card_range]; omega

abbrev Weight (d : ℕ) := ↥(weights d)

def xpow (i : ℕ) := (i - 3*(i%2))/2
def ypow (i : ℕ) := i%2

lemma weight_eq {i} (hi : i ≠ 1) : 2*xpow i + 3*ypow i = i := by
  unfold xpow ypow; omega

namespace Theta

variable (T : Theta) {d : ℕ}

/-- Weierstrass monomial as function (use off origin). -/
def mono (i : ℕ) (P : Pt) : ℂ := T.x P ^ xpow i * T.y P ^ ypow i

/-- Weierstrass monomial as section. -/
def mon (d i : ℕ) (u : Z) : ℂ :=
  T.sigma u ^ (d-i) * T.X u ^ xpow i * T.Y u ^ ypow i

lemma sec_mon {i} (hi : i ∈ weights d) : T.Sec d 0 (T.mon d i) := by
  obtain ⟨le,h⟩ := mem_weights.mp hi
  have := weight_eq h
  exact (((T.sec_sigma.pow _).mul (T.sec_X.pow _)).mul (T.sec_Y.pow _)).adjust
    (by omega) (by simp)

lemma mon_of_ne {i} (hi : i ∈ weights d) {u} (hu : pr u ≠ 0) :
    T.mon d i u = T.sigma u ^ d * T.mono i (pr u) := by
  obtain ⟨le,h⟩ := mem_weights.mp hi
  rw [mon,T.X_of_ne hu,T.Y_of_ne hu,mono,mul_pow,mul_pow,
      ←pow_mul,←pow_mul]
  trans T.sigma u ^ (d-i+(2*xpow i+3*ypow i)) *
    (T.x (pr u) ^ xpow i * T.y (pr u) ^ ypow i)
  · rw [pow_add,pow_add]; ring
  · rw [weight_eq h,Nat.sub_add_cancel le]

lemma mon_top (d) : T.mon d d 0 = (-1) ^ ypow d := by simp [mon]

lemma mon_lower {d i} (h : i < d) : T.mon d i 0 = 0 := by
  simp [mon,show d-i ≠ 0 by omega]

section Leading
variable {ι : Type*} (s : Finset ι) (i : ι → ℕ) (c : ι → ℂ)

/-- Any nontrivial sparse linear combination has well-defined leading coefficient. -/
lemma leading (hi : Set.InjOn i s) (h : ∀ j ∈ s, i j ≠ 1) (hn : ∃ j ∈ s, c j ≠ 0) :
    ∃ j ∈ s, c j ≠ 0 ∧ ∃ f, T.Sec (i j) 0 f ∧
      f 0 = c j * (-1) ^ ypow (i j) ∧
      ∀ u, pr u ≠ 0 → f u = T.sigma u ^ (i j) *
        ∑ l ∈ s, c l * T.mono (i l) (pr u) := by

  classical
  let t := s.filter fun j ↦ c j ≠ 0
  have nt : t.Nonempty := by simpa [t,Finset.Nonempty]
  obtain ⟨j,hj,max⟩ := t.exists_max_image i nt
  obtain ⟨js,nj⟩ := Finset.mem_filter.mp hj
  have w (l) (hl : l ∈ t) : i l ∈ weights (i j) :=
    mem_weights.mpr ⟨max _ hl,h _ (Finset.mem_filter.mp hl).1⟩
  refine ⟨j,js,nj,_, Sec.sum (s := t) (fun l hl ↦ (T.sec_mon (w l hl)).const_mul (c l)),
    ?_, fun u hu ↦ ?_⟩
  · rw [Finset.sum_eq_single_of_mem j hj,mon_top]
    intro l hl ne
    rw [mon_lower _ ((max _ hl).lt_of_ne (mt (hi (Finset.mem_filter.mp hl).1 js) ne)),mul_zero]
  · rw [←Finset.sum_subset (s₁ := t) (Finset.filter_subset _ s), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [T.mon_of_ne (w l hl) hu,mul_left_comm]
    · intro l hl not
      have : c l = 0 := by by_contra e; exact not (Finset.mem_filter.mpr ⟨hl,e⟩)
      rw [this,zero_mul]

lemma mono_indep (hi : Set.InjOn i s) (h : ∀ j ∈ s, i j ≠ 1)
    (eq : ∀ᶠ u in generic, ∑ l ∈ s, c l * T.mono (i l) (pr u) = 0) :
    ∀ j ∈ s, c j = 0 := by
  by_contra! ne
  obtain ⟨j,_,nj,f,hf,f0,e⟩ := T.leading s i c hi h ne
  have fne : f 0 ≠ 0 := by simp [f0,nj]
  refine fne (congrFun (hf.ext_generic (T.sec_zero _ _) ?_) 0)
  filter_upwards [generic_ne 0, eq] with u hu he
  rw [e u hu,he,mul_zero]

end Leading

def monMap (d : ℕ) : (Weight d → ℂ) →ₗ[ℂ] T.space d 0 where
  toFun c := ⟨_, Sec.sum (s := Finset.univ) (fun i _ ↦ (T.sec_mon i.property).const_mul (c i))⟩
  map_add' a b := Subtype.ext (funext fun u ↦ by simp [add_mul,Finset.sum_add_distrib])
  map_smul' c a := Subtype.ext (funext fun u ↦ by simp [Finset.mul_sum,mul_assoc])

lemma monMap_apply (c : Weight d → ℂ) (u) :
    (T.monMap d c).val u = ∑ i, c i * T.mon d i u := rfl

lemma sum_mon_of_ne (c : Weight d → ℂ) {u} (hu : pr u ≠ 0) :
    (∑ i, c i * T.mon d i u) = T.sigma u ^ d * ∑ i, c i * T.mono i (pr u) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [T.mon_of_ne i.property hu,mul_left_comm]

lemma monMap_bijective (d) : Bijective (T.monMap d) := by
  have inj : Injective (T.monMap d) := by
    rw [injective_iff_map_eq_zero]
    intro c e
    funext j
    refine T.mono_indep Finset.univ Subtype.val c Subtype.val_injective.injOn
      (fun i _ ↦ (mem_weights.mp i.property).2) ?_ j (Finset.mem_univ _)
    filter_upwards [generic_ne 0] with u hu
    have h : (T.monMap d c).val u = 0 := by rw [e]; rfl
    rw [monMap_apply,T.sum_mon_of_ne _ hu] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp [hu])
  refine ⟨inj,?_⟩
  rcases Nat.eq_zero_or_pos d with rfl|pos
  · intro f
    let i : Weight 0 := ⟨0,by simp [mem_weights]⟩
    refine ⟨Pi.single i (f.val 0), Subtype.ext (funext fun u ↦ ?_)⟩
    rw [monMap_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have h : T.Sec 0 0 f.val := f.property
      rw [Pi.single_eq_same,h.constant 0 u]
      simp [i,mon,xpow,ypow]
    · intro j _ ne
      simp [ne]

  · refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj
    have h := T.rr 0 (show (0:ℤ)<d by omega)
    simp [Weight,card_weights pos]
    omega

def coeff (d : ℕ) : T.space d 0 ≃ₗ[ℂ] (Weight d → ℂ) :=
  (LinearEquiv.ofBijective _ (T.monMap_bijective d)).symm

lemma coeff_expansion (f : T.space d 0) (u) :
    f.val u = ∑ i, T.coeff d f i * T.mon d i u :=
  congrArg (fun x ↦ x.val u) ((T.coeff d).symm_apply_apply f).symm

lemma Sec.expansion {T : Theta} {f} (hf : T.Sec d 0 f) :
    ∃ c : Weight d → ℂ, ∀ u, f u = ∑ i, c i * T.mon d i u := ⟨_, T.coeff_expansion ⟨f,hf⟩⟩

end Theta
end OAI.NumberTheory.RankCircuits.EC
