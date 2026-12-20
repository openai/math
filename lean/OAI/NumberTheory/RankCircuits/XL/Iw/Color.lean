module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Gen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)
open Auto

variable (p : Primes)

/-- Entry ordering used for polynomials. -/
def entries {R : Type} [CommRing R] (g : GL2 R) : Fin 4 → R := ![g.a,g.b,g.c,g.d]

namespace Color

section

variable (R : Type) [CommRing R]

/-- Linear expansion along three chosen nilpotents and the identity. -/
def lin : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun v := ![v 2 + v 3, v 0 + v 2, v 1 - v 2, v 3 - v 2]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i; fin_cases i <;> simp <;> ring

def unlin (h : R) : (Fin 4 → R) →ₗ[R] (Fin 4 → R) where
  toFun v :=
    let t := h * (v 0 - v 3)
    ![v 1 - t, v 2 + t, t, v 3 + t]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i; fin_cases i <;> simp <;> ring

lemma unlin_lin (h : R) (e : 2*h = 1) (v) : unlin R h (lin R v) = v := by
  have : h * (v 2 + v 3 - (v 3 - v 2)) = v 2 := by linear_combination (v 2) * e
  ext i; fin_cases i <;> simp [lin, unlin, this]

lemma map_lin {S : Type} [CommRing S] (f : R →+* S) (v) (i) :
    f (lin R v i) = lin S (f ∘ v) i := by
  fin_cases i <;> simp [lin]

lemma map_unlin {S : Type} [CommRing S] (f : R →+* S) (h) (v) (i) :
    f (unlin R h v i) = unlin S (f h) (f ∘ v) i := by
  fin_cases i <;> simp [unlin]

/-- Nonlinear remainder after dividing twice by scale `q=p²`. -/
def corr (q : R) (v : Fin 4 → R) : Fin 4 → R :=
  let x := v 0
  let y := v 1
  let z := v 2
  let s := v 3
  let m := y * z
  let c := y - z + q*m
  let d := -z + q*m
  let a := z + q*(x * c)
  let b := x + z + q*(x * d)
  ![x * c + s * a, x * d + s * b, m + s * c, m + s * d]

lemma map_corr {S : Type} [CommRing S] (f : R →+* S) (q) (v) (i) :
    f (corr R q v i) = corr S (f q) (f ∘ v) i := by
  fin_cases i <;> simp [corr]

def tint (q : R) (v : Fin 4 → R) : Fin 4 → R :=
  lin R v + q • corr R q v

lemma map_tint {S : Type} [CommRing S] (f : R →+* S) (q) (v) (i) :
    f (tint R q v i) = tint S (f q) (f ∘ v) i := by
  simp [tint, map_lin, map_corr]

end

local notation "O" => ℤ_[p]
local notation "q" => ((p.val : O) ^ 2)

set_option maxHeartbeats 400000 in
lemma entries_prism (v) :
    entries (prism p v) = entries 1 + q • tint O q v := by
  funext i; fin_cases i <;>
    simp [entries, prism, ray, third, tint, lin, corr] <;> ring

lemma half_exists (hp : 3 ≤ p.val) : ∃ h : O, 2 * h = 1 := by
  have u : IsUnit (2 : O) := by
    norm_cast
    simpa using (padic_isUnit_natCast p 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  exact u.exists_right_inv

lemma residue_tint_inj (hp : 3 ≤ p.val) (n : ℕ) (v w)
    (e : residue p n ∘ tint O q v = residue p n ∘ tint O q w) :
    residue p n ∘ v = residue p n ∘ w := by
  obtain ⟨h, he⟩ := half_exists p hp
  induction n with
  | zero =>
    funext i
    rw [Function.comp_apply, Function.comp_apply, residue_eq_iff]
    simp
  | succ n ih =>
    have hpre := ih (by
      funext i
      simp only [Function.comp_apply]
      rw [← castHom_residue p (show n ≤ n+1 by omega),
        ← castHom_residue p (show n ≤ n+1 by omega) (tint O q w i)]
      exact congrArg _ (congrFun e i))
    have ec (i) : residue p (n+1) (q * corr O q v i) = residue p (n+1) (q * corr O q w i) := by
      rw [residue_eq_iff, ← mul_sub, pow_succ']
      apply mul_dvd_mul (dvd_pow_self _ (by decide))
      rw [← residue_eq_iff, map_corr, map_corr, hpre]
    have el : residue p (n+1) ∘ lin O v = residue p (n+1) ∘ lin O w := by
      funext i
      have ei := congrFun e i
      simp only [Function.comp_apply, tint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, ec,
        add_left_inj] at ei
      exact ei
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← unlin_lin O h he v,
      ← unlin_lin O h he w, map_unlin, map_unlin, el]

lemma residue_tint_surj (hp : 3 ≤ p.val) (n : ℕ) (c : Fin 4 → O) :
    ∃ v : Fin 4 → ℕ, (∀ i, v i < p.val ^ n) ∧
    residue p n ∘ tint O q (fun i => v i) = residue p n ∘ c := by
  let f := fun a : Fin 4 → ZMod (p.val ^ n) =>
    residue p n ∘ tint O q (fun i => (a i).val)
  have inj : Function.Injective f := by
    intro a b e
    have h := residue_tint_inj p hp n _ _ e
    funext i
    simpa using congrFun h i
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj (residue p n ∘ c)
  exact ⟨fun i => (a i).val, fun i => ZMod.val_lt _, ha⟩

end Color

end OAI.NumberTheory.RankCircuits.XL.Iw
