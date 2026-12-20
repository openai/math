module

public import OAI.NumberTheory.RankCircuits.XL.EC.Compass
public import OAI.NumberTheory.RankCircuits.XL.EC.Coral
import Mathlib.NumberTheory.FLT.Polynomial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

def shock {R : Type*} [CommRing R] (a b : R) := -16*(4*a^3+27*b^2)

lemma map_shock {R S M : Type*} [CommRing R] [CommRing S] [FunLike M R S]
    [RingHomClass M R S] (f : M) (a b : R) :
    f (shock a b) = shock (f a) (f b) := by simp [shock,map_ofNat]

namespace Star.Track
open _root_.OAI.NumberTheory.RankCircuits.XL.EC.Star Polynomial

variable {K : Type} [Field K] [CharZero K] {A B : K[X]} (t : Track A B)

lemma power : shock A B = D t.a t.b ^ 5 := by
  unfold shock
  have s := syzygy t.a t.b
  rw [t.h,t.g] at s
  kron_ideal [s]

lemma sharp {x : K} (r : (D t.a t.b).eval x = 0) :
    A.eval x ≠ 0 ∧ (derivative (D t.a t.b)).eval x ≠ 0 := by
  let f := evalRingHom x
  change f _ = 0 at r
  have n := (t.unit.map f).ne_zero
  have h : f (H t.a t.b) ≠ 0 := by
    rw [map_H]
    rw [map_D] at r
    intro k
    obtain ⟨a,b⟩ := no_base r k
    apply n
    rw [determinant,map_sub,map_mul,map_mul,a,b]; ring
  constructor
  · rw [t.h,map_mul] at h
    exact right_ne_zero_of_mul h
  · have v := congrArg f (polar _ _ t.straight t.level)
    simp only [map_sub,map_mul,map_neg,map_pow,map_ofNat] at v
    change f _ ≠ 0
    kron_ideal [n,h,r,v]

lemma sharp_ne : D t.a t.b ≠ 0 := by
  intro k
  exact (t.sharp (x := 0) (by simp [k])).2 (by simp [k])

include t in
lemma shock_ne : shock A B ≠ 0 :=
  t.power.trans_ne (pow_ne_zero _ t.sharp_ne)

omit [CharZero K] in
private lemma mult (x : K) {p : K[X]} (n : p ≠ 0) (k : ℕ) :
    rootMultiplicity x (p^k) = k * rootMultiplicity x p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,rootMultiplicity_mul
      (mul_ne_zero (pow_ne_zero _ n) n),ih, Nat.succ_mul]

include t

lemma cusp {x : K} (r : (shock A B).eval x = 0) :
    A.eval x ≠ 0 ∧ rootMultiplicity x (shock A B) = 5 := by
  rw [t.power,eval_pow] at r
  have d : (D t.a t.b).eval x = 0 := by simpa using r
  obtain ⟨n,m⟩ := t.sharp d
  obtain ⟨q,e⟩ := dvd_iff_isRoot.mpr d
  rw [e] at m
  simp [derivative_mul] at m
  refine ⟨n,?_⟩
  rw [t.power,mult x t.sharp_ne,e,
    rootMultiplicity_mul (e.symm.trans_ne t.sharp_ne),rootMultiplicity_X_sub_C_self,
    rootMultiplicity_eq_zero m]

lemma grows : 0 < (D t.a t.b).natDegree := by
  by_contra! k
  have a : t.a ∣ D t.a t.b := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have b : t.b ∣ D t.a t.b := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have da := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd a t.sharp_ne).trans k))
  have db := derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero
    ((natDegree_le_of_dvd b t.sharp_ne).trans k))
  exact t.unit.ne_zero (by simp [determinant,da,db])

variable [IsAlgClosed K]

lemma wreck : ∃ x : K, (shock A B).eval x = 0 := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root _
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp t.grows))
  exact ⟨x,by rw [t.power,eval_pow,h]; simp⟩

lemma no_cube (p : K[X]) : p^3 ≠ shock A B := by
  intro e
  have n : p ≠ 0 := fun h => t.shock_ne (by simp [← e,h])
  obtain ⟨x,r⟩ := t.wreck
  have k := (t.cusp r).2
  rw [← e,mult x n] at k
  omega

omit [IsAlgClosed K] in
private lemma dry (p u b w : K[X]) (u' : u = 3*p) (b' : b = 3*p^2+A)
    (e : b^2 = 4*u*w)
    (v : shock A B = 8*b^3-432*w^2)
    (x : K) : w.eval x ≠ 0 := by
  intro r
  have i := congrArg (eval x) e
  simp [r] at i
  obtain ⟨a,k⟩ := t.cusp (x := x) (by rw [v]; simp [i,r])
  have y : u.eval x ≠ 0 := by
    rw [u']
    rw [b'] at i
    simp at i ⊢
    kron_ideal [i,a]
  have z : (8*u^2-27*b).eval x ≠ 0 := by simp [i,y]
  have l : u^2 * shock A B = b^3*(8*u^2-27*b) := by kron_ideal [e,v]
  have un : u ≠ 0 := fun h => y (by simp [h])
  have n := mul_ne_zero (pow_ne_zero 2 un) t.shock_ne
  have m := l.symm.trans_ne n
  have bn : b ≠ 0 := fun h => m (by simp [h])
  have o := congrArg (rootMultiplicity x) l
  rw [rootMultiplicity_mul n,rootMultiplicity_mul m,mult x un,mult x bn,k,
    rootMultiplicity_eq_zero y,rootMultiplicity_eq_zero z] at o
  omega

lemma no_flex (p : K[X]) : psi A B p ≠ 0 := by
  intro h
  let u := 3*p
  let b := 3*p^2+A
  let w := p^3+A*p+B
  unfold psi at h
  have e : b^2 = 4*u*w := by dsimp [b,u,w]; kron_ideal [h]
  have v : shock A B = 8*b^3-432*w^2 := by
    unfold shock b w
    kron_ideal [h]
  have y := dry t p u b w rfl rfl e v
  have bn : b ≠ 0 := by
    intro r
    obtain ⟨x,m⟩ := t.wreck
    rw [v,r] at m; simp [y] at m
  have d : w.degree = 0 := by
    by_contra n
    obtain ⟨x,g⟩ := IsAlgClosed.exists_root w n
    exact y x g
  let c := w.coeff 0
  have cn : c ≠ 0 := by unfold c; rw [coeff_zero_eq_eval_zero]; exact y _
  have cn2 : 432*c^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ cn)
  have W : w = C c := eq_C_of_degree_le_zero d.le
  rw [W,t.power] at v
  have k := flt_catalan (p := 5) (q := 3) (r := 3)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    t.sharp_ne one_ne_zero bn ⟨0,1,by simp⟩
    one_ne_zero cn2 (show (-8 : K) ≠ 0 by norm_num)
    (by rw [v]; simp [map_ofNat])
  exact t.grows.ne' k.1
