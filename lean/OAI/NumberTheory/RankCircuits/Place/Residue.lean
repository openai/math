module

public import OAI.NumberTheory.RankCircuits.Place.Weak

/-! # Residue fields for finite embeddings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open IsLocalRing

abbrev cpRes (p : Nat.Primes) := ResidueField (cpInt p)
abbrev cpRed (p : Nat.Primes) := residue (cpInt p)


lemma cpRed_zero (x : cpInt p) : cpRed p x = 0 ↔ ‖(x : Cp p)‖ < 1 := by
  rw [residue_eq_zero_iff, ← not_iff_not, notMem_maximalIdeal, not_lt]
  constructor
  · rintro ⟨u,rfl⟩
    let y : cpInt p := ↑(u⁻¹)
    calc
      (1:ℝ) = ‖(↑((↑u : cpInt p) * y) : Cp p)‖ := by simp [y]
      _ ≤ _ := by
        change ‖(↑(↑u : cpInt p) : Cp p) * y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) y.prop
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : Cp p)⁻¹, ?_⟩, Subtype.ext ?_⟩
    · show ‖_‖ ≤ 1; rw [norm_inv]
      exact inv_le_one_of_one_le₀ hx
    · exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))

lemma cpRed_eq (x y : cpInt p) : cpRed p x = cpRed p y ↔ ‖(x : Cp p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, cpRed_zero]; rfl

scoped instance cpResChar (p : Nat.Primes) : CharP (cpRes p) p.val := by
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p), cpRed_zero]
  simpa using cp_p_lt p


def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

omit [NumberField K] in
section
lemma mem_padCenter (v : FinEmb K p) (x : 𝓞 K) : x ∈ padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)

lemma cpResEmb_eq (v : FinEmb K p) (x y : 𝓞 K) :
    cpResEmb v x = cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _

end

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_ne (p : Nat.Primes) : padBase p ≠ ⊥ := by simp [padBase, p.prop.ne_zero]


scoped instance (p : Nat.Primes) : (padBase p).IsMaximal := by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h := Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

omit [NumberField K] in
scoped instance (v : FinEmb K p) : (padCenter v).LiesOver (padBase p) where
  over := by
    ext x
    simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]

lemma padCenter_ne (v : FinEmb K p) : padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _

scoped instance (v : FinEmb K p) : (padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)

lemma padCenter_eq {v w : FinEmb K p} : padCenter v = padCenter w ↔ padAV v = padAV w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,hy,hy'⟩ := weak_single w 1 (by simp) (fun _ => 1) (by simp)
    have hm : y ∈ padCenter w := h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a : cpResEmb w y = cpResEmb w 1 := (cpResEmb_eq ..).mpr (hy w rfl)
    have b : cpResEmb w y = 0 := hm
    simp [a] at b
  · intro h; ext x; rw [mem_padCenter, mem_padCenter]
    exact iff_of_eq (congrArg (fun (u : AbsoluteValue K ℝ) => u x < 1) h)


lemma padCongr_norm {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1) : padAV w = padAV v := by
  rw [← padCenter_eq]; ext x
  have e : cpResEmb w x = cpResEmb v x ^ n := by
    rw [← map_pow, cpResEmb, cpResEmb, RingHom.comp_apply, RingHom.comp_apply, cpRed_eq]
    change ‖w x - v (↑(x ^ n) : K)‖ < 1
    simpa using h x
  change cpResEmb w x = 0 ↔ cpResEmb v x = 0
  simp [e,hn]

lemma padCongr_ext {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1)
    (x : K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x ^ n‖ < 1 := by
  have e := padCongr_norm hn h
  obtain ⟨y,hy,_⟩ := weak_single v x hx (fun _ => 1) (by simp)
  let a : cpInt p := ⟨v x,hx⟩
  let b : cpInt p := ⟨w x, show padAV w x ≤ 1 by rw [e]; exact hx⟩
  have h₁ := (cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂ := (cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a^n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow, cpRed_eq]
  exact h y

end OAI.NumberTheory.RankCircuits
