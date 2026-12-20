module

public import OAI.NumberTheory.RankCircuits.W.Xi

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spindle

variable {p : Nat.Primes}

open W

lemma teich_pow {t : Ainf p} (ht : IsTeich t) (i : ℤ) (n : ℕ) :
    ghost i t ^ p.val ^ n = ghost (i+n) t := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih, Nat.cast_succ, ← add_assoc, ht.ghost]

lemma residue_pow (t : Ainf p) (n : ℕ) :
    (p.val : Ainf p) ∣ t ^ p.val ^ n - phi n t := by


  rw [← sub_add_sub_cancel _ (head t ^ p.val ^ n)]
  refine dvd_add ((head_dvd t).trans (sub_dvd_pow_sub_pow ..)) ?_
  have : head t ^ p.val ^ n = phi n (head t) := by
    ext i; rw [map_pow, ghost_phi, teich_pow (head_teich _)]
  rw [this, ← head_phi]
  exact dvd_sub_comm.mpr (head_dvd _)

@[no_expose] private def sub (p : Nat.Primes) (f : ℕ+) : Subring (Ainf p) :=
  (phi f.val).toRingHom.eqLocus (RingHom.id _)

@[no_expose] def Base (p : Nat.Primes) (f : ℕ+) := ↥(sub p f)

namespace Base

variable {f : ℕ+}

@[no_expose] instance : CommRing (Base p f) := inferInstanceAs (CommRing ↥(sub p f))

@[no_expose] def inc : Base p f →+* Ainf p := (sub p f).subtype

lemma inj : Function.Injective (inc (p := p) (f := f)) := Subtype.val_injective

lemma fixed (x : Base p f) : phi f.val (inc x) = inc x :=
  (show ↥(sub p f) from x).property

lemma mem (t : Ainf p) (h : phi f.val t = t) : ∃ x : Base p f, inc x = t :=
  ⟨(⟨t,h⟩ : sub p f),rfl⟩

def age (i : ℤ) : Base p f →+* Cp p := (ghost i).comp inc

instance : Nontrivial (Base p f) := (age 0).domain_nontrivial

lemma bound (x : Base p f) (i) : ‖age i x‖ ≤ 1 := norm_ghost_le ..


lemma dvd_of_inc {x y : Base p f} (hr : IsRegular (inc x)) (h : inc x ∣ inc y) : x ∣ y := by
  obtain ⟨t,e⟩ := h
  have ht : phi f.val t = t := by
    apply hr.left
    beta_reduce
    conv => lhs; lhs; rw [← fixed x]
    rw [← map_mul, ← e, fixed]
  obtain ⟨z,rfl⟩ := mem t ht
  exact ⟨z,inj (by rw [map_mul,e])⟩

lemma unit (x : Base p f) (i) : IsUnit x ↔ ‖age i x‖ = 1 := by
  rw [age, RingHom.comp_apply, ← unit_ghost]
  exact ⟨fun h => h.map _, fun h =>
    isUnit_of_dvd_one (dvd_of_inc h.isRegular h.dvd)⟩

lemma p_not_unit : ¬ IsUnit (p.val : Base p f) := by
  rw [unit _ 0,map_natCast,cp_norm_p]
  exact (inv_lt_one_of_one_lt₀ (q_gt p)).ne

lemma p_dvd (x : Base p f) : (p.val : Base p f) ∣ x ↔ ¬ IsUnit x := by
  refine ⟨fun h u => p_not_unit (isUnit_of_dvd_unit h u), fun h => ?_⟩
  apply dvd_of_inc
  · rw [map_natCast]; exact regular
  rw [map_natCast,← head_eq_zero]
  rw [unit x 0,age,RingHom.comp_apply,ghost_head_unit] at h
  apply (head_teich _).eq_zero_of_ghost 0
  rw [← norm_eq_zero]
  have e := teich_pow (head_teich (inc x)) 0 f.val
  rw [← ghost_phi, ← head_phi, fixed] at e


  by_contra hn
  have hlt := pow_lt_pow_right_of_lt_one₀ ((norm_nonneg _).lt_of_ne (Ne.symm hn))
    ((norm_ghost_le ..).lt_of_ne h) (one_lt_pow₀ p.prop.one_lt f.pos.ne')
  rw [pow_one, ← norm_pow,e] at hlt
  exact lt_irrefl _ hlt

instance : IsLocalRing (Base p f) := by
  constructor
  intro a b e
  by_contra! h
  exact p_not_unit (isUnit_of_dvd_one (e ▸ dvd_add ((p_dvd a).mpr h.1) ((p_dvd b).mpr h.2)))

lemma mod_p (x : Base p f) : (p.val : Base p f) ∣ x ^ p.val ^ f.val - x := by
  apply dvd_of_inc
  · rw [map_natCast]; exact regular
  simpa [fixed] using residue_pow (inc x) f.val

end Base

lemma factor {S : Type*} [CommRing S] (u : S) (x : S) (hex : ¬ ∀ n : ℕ, u^n ∣ x)
    (hd : ∀ y : S, ¬ IsUnit y → u ∣ y) :
    ∃ (n : ℕ) (a : S), IsUnit a ∧ x = u^n * a := by
  by_contra! h
  apply hex
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a,e⟩ := ih
    rw [pow_succ,e]
    exact mul_dvd_mul_left _ (hd a fun hu => h n a hu e)


namespace Base

variable {f : ℕ+}

lemma form (x : Base p f) (hx : x ≠ 0) :
    ∃ (n : ℕ) (a : Base p f), IsUnit a ∧ x = (p.val:Base p f)^n * a := by
  apply factor _ _ _ (fun y => (p_dvd y).mpr)
  intro h
  apply hx
  apply inj
  rw [map_zero]
  exact W.separated _ (fun n => by simpa using map_dvd inc (h n))

instance : IsDomain (Base p f) := by
  apply Function.Injective.isDomain (age 0)
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨n,a,u,rfl⟩ := form x hn
  rw [map_mul,map_pow,map_natCast] at hx
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)) (u.map _).ne_zero hx

instance : IsPrincipalIdealRing (Base p f) where
  principal I := by
    classical
    by_cases hz : I = ⊥
    · subst I; infer_instance
    let u := (p.val : Base p f)
    have take {n : ℕ} {a : Base p f} (ha : IsUnit a) (h : u^n * a ∈ I) : u^n ∈ I := by
      obtain ⟨b,e⟩ := ha.exists_right_inv
      simpa [mul_assoc,e] using I.mul_mem_right b h
    have ex : ∃ n : ℕ, u^n ∈ I := by
      obtain ⟨x,hm,hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      obtain ⟨n,a,h,rfl⟩ := form x hx
      exact ⟨n,take h hm⟩


    refine ⟨u^Nat.find ex,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Nat.find_spec ex))⟩
    intro x hm
    apply Ideal.mem_span_singleton.mpr
    by_cases h : x = 0
    · simp [h]
    obtain ⟨n,a,hu,rfl⟩ := form x h
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.find_min' ex (take hu hm))) _

lemma p_prime : Prime (p.val : Base p f) := by
  refine ⟨?_, p_not_unit, ?_⟩
  · intro h
    have := congrArg (age 0) h
    rw [map_natCast, map_zero] at this
    exact (W.p_unit p).ne_zero this
  · intro a b
    rw [p_dvd,p_dvd,p_dvd]
    exact fun h => not_and_or.mp (fun hh => h (hh.1.mul hh.2))

end Base

end OAI.NumberTheory.RankCircuits.Spindle
