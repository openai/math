module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Spark
public import OAI.NumberTheory.RankCircuits.XL.Gal.Transport
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Face (p : Nat.Primes) where
  odd : 2 < (p : ℕ)
  r : LRes p p
  upper (g) : r.rho g 1 0 = 0
  diagonal : r.rho (tau p) 0 1 = 0

lemma two_ne (hp : 2 < (p : ℕ)) : (2 : F p) ≠ 0 := by
  exact_mod_cast (show ((2 : ℕ) : F p) ≠ 0 from fun h =>
    Nat.not_dvd_of_pos_of_lt (by decide) hp ((CharP.cast_eq_zero_iff _ _ _).mp h))

lemma det_eq (r : LRes p p) (g : G p) : (r.rho g).det = ω p g := r.det g

lemma pair_eq (r : LRes p p) {g : G p} (h : r.rho g 1 0 = 0) :
    r.rho g 0 0 * r.rho g 1 1 = ω p g := by
  rw [← det_eq r,Matrix.det_fin_two,h,mul_zero,sub_zero]

lemma pair_ne (hp : 2 < (p : ℕ)) (r : LRes p p) (h : r.rho (tau p) 1 0 = 0) :
    r.rho (tau p) 0 0 ≠ r.rho (tau p) 1 1 := by
  intro he
  have e := pair_eq r h
  rw [he,← sq] at e
  have ne := (mul_ne_zero_iff.mp ((pair_eq r h).symm ▸ char_ne (ω p) (tau p))).2
  obtain ⟨k,hk⟩ := p.2.odd_of_ne_two hp.ne'
  apply Nat.not_dvd_of_pos_of_lt (m := ((p : ℕ)-1)) (n := k) (by omega) (by omega)
  apply (ω_prim p).dvd_of_pow_eq_one
  rw [← e, ← pow_mul, show 2*k = ((p : ℕ)-1) by omega]
  exact ZMod.pow_card_sub_one_eq_one ne

lemma mm {A : Type} [CommRing A] (X Y : Mat A) (i j : Fin 2) :
    (X*Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]

lemma entry_eq {A : Type} {X Y : Mat A} (h : X = Y) (i j : Fin 2) : X i j = Y i j := h ▸ rfl

lemma commute_diagonal {T X : Mat (F p)} (hl : T 1 0 = 0) (hu : T 0 1 = 0)
    (hne : T 0 0 ≠ T 1 1) (h : X*T = T*X) : X 1 0 = 0 ∧ X 0 1 = 0 := by
  constructor
  · have e := entry_eq h 1 0
    rw [mm,mm,hl,mul_zero,zero_mul,add_zero,zero_add,mul_comm] at e
    by_contra ne
    exact hne (mul_right_cancel₀ ne e)
  · have e := entry_eq h 0 1
    rw [mm,mm,hu,mul_zero,zero_mul,add_zero,zero_add,mul_comm] at e
    by_contra ne
    exact hne (mul_right_cancel₀ ne e.symm)

lemma diagonal_pow {T : Mat (F p)} (hl : T 1 0 = 0) (hu : T 0 1 = 0) : T ^ (p : ℕ) = T := by
  let v i := T i i
  have he : T = Matrix.diagonal v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v,hl,hu]
  have hv : v ^ (p : ℕ) = v := funext fun _ => ZMod.pow_card _
  rw [he,Matrix.diagonal_pow,hv]

end OAI.NumberTheory.RankCircuits.XL.Pit
