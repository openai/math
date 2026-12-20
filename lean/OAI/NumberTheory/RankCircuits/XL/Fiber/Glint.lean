module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Cover
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Rotor

/-!
# The leading-term calculation at depth one: constants

Here we begin the calculation for the nonsplit torus norm and the
wild-inertia difference. At knots on (sufficiently ramified) pages at
depth one, we want to verify hypotheses of the Mic theory, which asks
for leading terms of local equations with specified action.

This file handles constants. Set up the eigenvalues lifting conjugate
primitive elements of the quadratic residue extension, and calculate
how inertia scales the leading term of the constant uniformizer.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Rotor

/-- Integral constant and its residue. -/
def Glint (A : Page q) (f : X) (r : kL q) : Prop :=
  ∃ c ∈ A.K, v q c ≤ 1 ∧ f = constX c ∧ rem q c = r

namespace Glint

variable {A : Page q} {f g : X} {r s : kL q}

lemma add (h : Glint A f r) (k : Glint A g s) : Glint A (f+g) (r+s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,y,rfl,rfl⟩ := k
  exact ⟨_,add_mem c d,by mist only [x,y],(map_add ..).symm,rem_add q x y⟩

lemma sub (h : Glint A f r) (k : Glint A g s) : Glint A (f-g) (r-s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,y,rfl,rfl⟩ := k
  exact ⟨_,sub_mem c d,by mist only [x,y],(map_sub ..).symm,rem_sub q x y⟩

lemma mul (h : Glint A f r) (k : Glint A g s) : Glint A (f*g) (r*s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,y,rfl,rfl⟩ := k
  exact ⟨_,mul_mem c d,by mist only [x,y],(map_mul ..).symm,rem_mul q x y⟩

lemma div (h : Glint A f r) (k : Glint A g s) (n : s ≠ 0) : Glint A (f/g) (r/s) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  obtain ⟨_,d,_,rfl,rfl⟩ := k
  have y := (rem_ne_zero q).mp n
  exact ⟨_,div_mem c d,by mist only [x,y],(map_div₀ ..).symm,rem_div_unit _ _ y⟩

lemma pow (h : Glint A f r) (i : ℕ) : Glint A (f^i) (r^i) := by
  obtain ⟨_,c,x,rfl,rfl⟩ := h
  exact ⟨_,pow_mem c _,by mist only [x],(map_pow ..).symm,rem_pow ..⟩

lemma nat (A : Page q) (i : ℕ) : Glint A i i :=
  ⟨i, natCast_mem .., by mist only, (map_natCast ..).symm,rem_natCast ..⟩

lemma one (A : Page q) : Glint A 1 1 := by simpa using nat A 1

variable [FiberAPI] (h : Glint A f r)
include h

lemma mem (x : A.Point) : f ∈ x.R := by
  obtain ⟨_,c,v,rfl,_⟩ := h
  exact x.constants (A.integral c v)

lemma small (x : A.Point) : f ∈ x.m ↔ r = 0 := by
  obtain ⟨_,c,v,rfl,rfl⟩ := h
  rw [x.const_small c,rem_zero_iff q v]

lemma unit (n : r ≠ 0) (x : A.Point) : UnitAt x.R f := by
  have : f ∉ x.m := (h.small x).not.mpr n
  silk [x.ring,h.mem x]

lemma equal (k : Glint A g r) (x : A.Point) : f - g ∈ x.m :=
  ((h.sub k).small x).mpr (sub_self _)

end Glint

variable {A : Page q}

namespace Rotor

section
variable (q : Primes)

lemma cool_full : Cool q (q.val ^ 2 - 1) :=
  tame_degree q (by decide)

lemma cool_plus : Cool q (q.val + 1) :=
  (Nat.dvd_add_right dvd_rfl).not.mpr (Nat.not_dvd_of_pos_of_lt Nat.one_pos q.2.one_lt)

lemma fac : q.val ^ 2 - 1 = (q.val - 1) * (q.val + 1) := by
  simpa [mul_comm] using Nat.sq_sub_sq q.val 1

def amber (q : Primes) := arch (zeta (q.val ^ 2 - 1))
def alpha (q : Primes) := constX (amber q)
def beta (q : Primes) := alpha q ^ q.val
def glimmer (q : Primes) := beta q / alpha q

lemma amber_rem : rem q (amber q) = a q := rem_arch ..

lemma amber_prim : IsPrimitiveRoot (amber q) (q.val ^ 2 - 1) :=
  have : NeZero (q.val ^ 2 - 1) := ⟨(cool_full q).ne⟩
  zeta_primitive _

lemma amber_mem : amber q ∈ snow q :=
  roots_away (cool_full q) _ (amber_prim q).pow_eq_one

lemma alpha_prim : IsPrimitiveRoot (alpha q) (q.val ^ 2 - 1) :=
  (amber_prim q).map_of_injective constX.injective

lemma alpha_ne : alpha q ≠ 0 := (alpha_prim q).ne_zero (cool_full q).ne
lemma beta_ne : beta q ≠ 0 := pow_ne_zero _ (alpha_ne q)

lemma glimmer_mul : glimmer q * alpha q = beta q :=
  div_mul_cancel₀ _ (alpha_ne q)

lemma glimmer_prim : IsPrimitiveRoot (glimmer q) (q.val + 1) := by
  have e : alpha q ^ (q.val - 1) = glimmer q := by
    rw [glimmer,beta,pow_sub₀ _ (alpha_ne q) q.2.one_lt.le,pow_one,div_eq_mul_inv]
  rw [← e]
  exact (alpha_prim q).pow (cool_full q).pos (fac q)

lemma alpha_sub_beta : alpha q - beta q ≠ 0 := by
  rw [Ne,sub_eq_zero,eq_comm,← div_eq_one_iff_eq (alpha_ne q)]
  exact (glimmer_prim q).ne_one (Nat.succ_lt_succ q.2.pos)

end

lemma alpha_glint (A : Page q) : Glint A (alpha q) (a q) :=
  ⟨_,A.snow_le (amber_mem q),((rem_ne_zero q).mp (by rw [amber_rem]; exact a_ne q)).le,
    rfl,amber_rem q⟩

lemma beta_glint (A : Page q) : Glint A (beta q) (b q) :=
  (alpha_glint A).pow _

lemma glimmer_glint (A : Page q) : Glint A (glimmer q) (b q / a q) :=
  (beta_glint A).div (alpha_glint A) (a_ne q)

variable [FiberAPI] (x : A.Point)

lemma hub : UnitAt x.R (alpha q) ∧ UnitAt x.R (beta q) ∧
    UnitAt x.R (alpha q - beta q) :=
  ⟨(alpha_glint A).unit (a_ne q) x,(beta_glint A).unit (b_ne q) x,
    ((alpha_glint A).sub (beta_glint A)).unit (sub_ne_zero.mpr (different q).symm) x⟩

lemma spoke : Spoke x.R x.m (q.val + 1) (glimmer q) where
  unit := (glimmer_glint A).unit (div_ne_zero (b_ne q) (a_ne q)) x
  pow := by rw [(glimmer_prim q).pow_eq_one,sub_self]; exact zero_mem _
  lower i p l := by
    rw [(((glimmer_glint A).pow i).sub (Glint.one A)).small x,sub_eq_zero]
    exact fun e => l.not_ge (Nat.le_of_dvd p ((ratio_prim q).dvd_of_pow_eq_one _ e))

end Rotor

lemma Verse.alpha_fixed [FiberAPI] {P τ} {k : Kq q} (h : Verse P τ k) :
    P • alpha q = alpha q := by
  rw [alpha,smul_constX,h.base,rise_fix q h.inert (amber_mem q)]

lemma Verse.beta_fixed [FiberAPI] {P τ} {k : Kq q} (h : Verse P τ k) :
    P • beta q = beta q := by
  rw [beta,smul_pow',h.alpha_fixed]

namespace Page

/-- Ramification condition for the depth-one local equation.
The assigned weight for each nonconstant coordinate is d. -/
structure Ripe (A : Page q) (d : ℕ) : Prop where
  depth : A.n = 1
  pos : 0 < d
  value : v q (A.π ^ d) ^ (q.val ^ 2 - 1) = v q q.val

lemma to_ripe (e : A.n = 1) : ∃ B, A ≤ B ∧ ∃ d, Ripe B d := by
  obtain ⟨w,ew⟩ := IsAlgClosed.exists_pow_nat_eq (q.val : ℂ) (cool_full q).pos
  obtain ⟨T,t⟩ := Terrace.cover q w
  obtain ⟨U,i,j⟩ := exists_ge_ge A.toTerrace T
  let B : Page q :=
    ⟨U,A.N,A.tame,A.step,A.n,A.ground.trans i⟩
  have nq : (q.val : ℂ) ≠ 0 := by exact_mod_cast q.2.ne_zero
  have wn : w ≠ 0 := by
    intro h
    rw [h,zero_pow (cool_full q).ne] at ew
    exact nq ew.symm
  have lt : v q w < 1 := by
    mist only [congrArg (v q) ew,v_p_lt_one q]
  obtain ⟨d,ed⟩ := B.uniform.pow (Terrace.mono j t) wn lt.le
  refine ⟨B,⟨dvd_rfl,i⟩,d,e,?_,?_⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at ed
    exact lt.ne ed
  rw [map_pow,← ed,← map_pow,ew]

/-- Scaling factor of the constant parameter. -/
def twirl (A : Page q) (τ : GLoc q) :=
  constX (rise q τ A.π / A.π)

variable {τ : GLoc q} {d : ℕ}

private lemma twirl_glint (A : Page q) (h : τ ∈ inertia q) :
    Glint A (A.twirl τ) (rem q (rise q τ A.π / A.π)) ∧
    rem q (rise q τ A.π / A.π) ≠ 0 := by
  have e : v q (rise q τ A.π / A.π) = 1 := by
    rw [map_div₀,v_rise,div_self ((v q).pos A.uniform.2.1).ne']
  exact ⟨⟨_,div_mem (A.inert h _ A.uniform.1) A.uniform.1,e.le,rfl,rfl⟩,
    (rem_ne_zero q).mpr e⟩

variable [FiberAPI]

lemma twirl_action {P} {k : Kq q} (h : Verse P τ k) (A : Page q) :
    P • A.z = A.twirl τ * A.z := by
  rw [twirl,A.z_eq,smul_constX,h.base,← map_mul,div_mul_cancel₀ _ A.uniform.2.1]

lemma twirl_unit (x : A.Point) (h : τ ∈ inertia q) : UnitAt x.R (A.twirl τ) :=
  (twirl_glint A h).1.unit (twirl_glint A h).2 x

lemma twirl_wild (x : A.Point) (h : τ ∈ inertia q) (w : τ ∈ wild q) (d : ℕ) :
    A.twirl τ ^ d - 1 ∈ x.m := by
  obtain ⟨z,e⟩ := exists_v_local q A.π
  have n : z ≠ 0 := norm_pos_iff.mp (e.symm ▸ (v q).pos A.uniform.2.1)
  have g := (twirl_glint A h).1.pow d
  rw [rem_hue q h e,wild_iff_hue.mp w z n,one_pow] at g
  exact g.equal (Glint.one A) x

lemma Ripe.twirl (r : A.Ripe d) (x : A.Point) :
    A.twirl (tau q) ^ d - alpha q ∈ x.m := by
  have e := rem_tau q (cool_full q) (m := 1) (x := A.π ^ d) (by rw [r.value,zpow_one])
  rw [map_pow,← div_pow,rem_pow,zpow_one,rem_arch] at e
  have g := (twirl_glint A (tau_mem q)).1.pow d
  rw [e] at g
  exact g.equal (alpha_glint A) x

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
