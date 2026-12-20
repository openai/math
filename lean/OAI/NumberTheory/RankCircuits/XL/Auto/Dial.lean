module

public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeHat
public import OAI.NumberTheory.RankCircuits.XL.Auto.Line
public import OAI.NumberTheory.RankCircuits.XL.Auto.Fixed
public import OAI.NumberTheory.RankCircuits.XL.Auto.Fricke
public import OAI.NumberTheory.RankCircuits.XL.Auto.Contract

/-!
# The diagonal dial: scaling and a period

Invariance by a local special linear factor implies that some power of
the associated rational dial acts trivially, on each fixed vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace GL2

variable {R : Type*} [CommRing R]

/-- Diagonal (a, 1/a). -/
def dial : Rˣ →* GL2 R where
  toFun u := diagA u * diagD (u⁻¹)
  map_one' := by simp
  map_mul' a b := by
    rw [mul_inv, map_mul,map_mul, mul_assoc, ← mul_assoc (diagA b),
      (commute_diagA_diagD ..).eq]
    simp [mul_assoc]

variable (u v : Rˣ)

@[simp] lemma dial_a : (dial u).a = u := by simp [dial,-map_inv]
@[simp] lemma dial_b : (dial u).b = 0 := by simp [dial,-map_inv]
@[simp] lemma dial_c : (dial u).c = 0 := by simp [dial,-map_inv]
@[simp] lemma dial_d : (dial u).d = ↑(u⁻¹) := by simp [dial,-map_inv]

@[simp] lemma det_dial : det (dial u) = 1 := by simp [dial,-map_inv]

@[simp] lemma map_dial {S : Type*} [CommRing S] (f : R →+* S) :
    map f (dial u) = dial (Units.map f.toMonoidHom u) := by simp [dial]

lemma dial_commute_diagA : Commute (dial u) (diagA v) := by
  unfold Commute SemiconjBy
  ext <;> simp [mul_comm]

lemma dial_mul_upper (x : R) :
    dial u * upper x = upper ((u : R)^2 * x) * dial u := by
  change diagA _ * diagD _ * _ = _ * (diagA _ * diagD _)
  rw [mul_assoc,diagD_mul_upper,inv_inv, ← mul_assoc,diagA_mul_upper,mul_assoc,sq,mul_assoc]

end GL2

open scoped OnePoint

namespace QG

def dial : ℚˣ →* QG where
  toFun u := ⟨GL2.dial u, by simp⟩
  map_one' := QG.ext (map_one _)
  map_mul' _ _ := QG.ext (map_mul ..)

variable (u : ℚˣ)

@[simp] lemma dial_m : (dial u).m = GL2.dial u := rfl

@[simp] lemma dial_infty : dial u • (∞ : P) = ∞ := by simp

lemma dial_coe (x : ℚ) :
    dial u • (x : P) = ↑((u : ℚ)^2 * x) := by
  rw [smul_coe,dial_m,GL2.dial_c,zero_mul,zero_add,GL2.dial_d,ratio_ne_zero _ (Units.ne_zero _)]
  simp [sq,mul_comm,mul_left_comm]

end QG

/-- Rational dial at q. -/
def dialQ (q : Primes) : QG := QG.dial (primeRat q)

variable (q : Primes)

lemma qrat_dialQ (l : Primes) : qrat l (dialQ q) = GL2.dial (fieldUnit l (primeRat q)) :=
  GL2.map_dial ..

lemma commute_dialQ (u : UnitHat) :
    Commute (irat (dialQ q)) (ig (KA.diagA u)) := by
  unfold Commute SemiconjBy
  apply GA.ext
  intro l
  rw [map_mul,map_mul,evG_irat,qrat_dialQ]
  simp
  exact (GL2.dial_commute_diagA ..).eq

lemma kin_dial (u : ℤ_[q]ˣ) :
    kin q (GL2.dial u) = GL2.dial (kinUnit q u) :=
  GL2.map_dial ..

lemma split_dialQ (n : ℕ) :
    irat (dialQ q) ^ n =
      ig ((fun l => GL2.dial (primeHat q l) : KA) ^ n) *
      hereG q (GL2.dial (uniformizer q) ^ n) := by
  apply GA.ext
  intro l
  rw [map_pow,evG_irat,qrat_dialQ]
  rcases eq_or_ne l q with rfl | ne
  · simp
  · simp [ne,kin_dial,kinUnit_primeHat ne]

section

variable {X : Type*} [MulAction GA X]

/-- Local SL-invariance. -/
def SLFixed (x : X) : Prop :=
  ∀ g : Gq q, g.det = 1 → hereG q g • x = x

variable {q} {x : X}

lemma SLFixed.shift (h : SLFixed q x) (a : GA) : SLFixed q (a • x) := by
  intro g hg
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, show
    a⁻¹ * hereG q g * a = _ from (inv_inv a ▸ conjugate_hereG q (a⁻¹) g)]
  exact h _ (by simp [hg])

lemma SLFixed.period [AdSmooth X] (h : SLFixed q x) :
    ∃ T : ℕ, T ≠ 0 ∧ ∀ n : ℕ, T ∣ n → irat (dialQ q) ^ n • x = x := by
  obtain ⟨N,hN,f⟩ := exists_fixed_full x
  have : NeZero N := ⟨hN⟩
  let k : KA := fun l => GL2.dial (primeHat q l)
  refine ⟨orderOf (KA.res N k), (orderOf_pos _).ne', fun n hn => ?_⟩
  rw [split_dialQ,mul_smul,h _ (by simp)]
  exact f.eq_ig ((Level.mem_full ..).mpr (by rw [map_pow]; exact orderOf_dvd_iff_pow_eq_one.mp hn))

end

lemma turn_dial_w :
    GL2.turn * GL2.dial (uniformizer q) * Hecke.w q 1 =
      Hecke.w q 1 * GL2.turn := by
  have h := q.property.ne_zero
  ext <;> simp [h]

lemma SLFixed.of_pair {X : Type*} [MulAction GA X]
    {q : Primes} {x y : X}
    (hx : Sph q x) (hy : Sph q y) (e : x = Wq q 1 • y) :
    SLFixed q x := by
  intro g hg
  change hereG q g ∈ MulAction.stabilizer GA x
  apply hereG_SL_of_contract _ q (fun k _ => hx.eq k) (hereG q (GL2.dial (uniformizer q)))
    _ ((uniformizer q : ℚ_[q])^2) _ _ g hg
  · have t : hereG q GL2.turn = hereK q GL2.turn := by rw [← kin_turn,hereG_kin]
    rw [MulAction.mem_stabilizer_iff]
    apply MulAction.injective (hereG q GL2.turn)
    beta_reduce
    conv => rhs; rw [t,hx.eq]
    rw [e,Wq,← mul_smul,← mul_smul,← map_mul,← map_mul,turn_dial_w,map_mul,mul_smul,t,hy.eq]
  · rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by decide)
  · rw [evG_hereG]
    exact GL2.dial_mul_upper _

end OAI.NumberTheory.RankCircuits.XL.Auto
