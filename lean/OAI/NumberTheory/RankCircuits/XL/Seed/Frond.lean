module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Salve
public import OAI.NumberTheory.RankCircuits.XL.Seed.Cottage

import OAI.NumberTheory.RankCircuits.XL.Seed.Couple
import OAI.NumberTheory.RankCircuits.XL.North.Current
import OAI.Algebra.Order.MultiplicationBounds

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North Gal Filter
open scoped ComplexConjugate

/-! The meromorphic setup of the seed. -/

def clearDay (r : GRes trio) (q : Nat.Primes) : Prop := r.rho (loc q (frob q)) = 1

structure Frond (r : GRes trio) where
  S : GQ →* Mat ℤ_[trio]
  det (g) : (S g).det = tee (cycl₁ trio g)
  ker (g) : S g = 1 ↔ r.rho g = 1
  red (g) : PadicInt.toZMod.mapMatrix (S g) = r.rho g
  R : GQ →* Mat ℂ
  tiara : Tiara r R
  trace (g) : beam trio (R g).trace = algebraMap _ _ (S g).trace
  E : Echo
  organic : E ∈ Echo.organic
  hears : ∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+,
    E (q,k) = (R ((loc q (frob q)) ^ k.val)).trace
  C : ℚ
  ε : ℂ
  mirror : Mirror E 1 C ε
  twirls : Twirls (clearDay r) E 1 C ε
  cost : ∀ q ≠ trio, (r.Ur q → padicValRat q C ≤ 0) ∧ (r.Tame q → padicValRat q C ≤ 2)

namespace Frond
variable {r : GRes trio} (w : Frond r)

open UpperHalfPlane CongruenceSubgroup

def lvl : ℕ := 3 * w.C.num.natAbs

def Realized : Prop :=
  ∃ f : ModularForm (Gamma1 w.lvl) 1, Doffs f w.lvl ∧
    ∀ n, (qExpansion 1 f).coeff n = w.E.coeff n

lemma num_pos : 0 < w.C.num := Rat.num_pos.mpr w.mirror.pos

lemma lvl_pos : 0 < w.lvl := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr w.num_pos.ne')

lemma lvl_dvd : trio.val ∣ w.lvl := dvd_mul_right ..

lemma lvl_rat : (w.lvl : ℚ) = w.C * (3 * w.C.den) := by
  rw [lvl,Nat.cast_mul,Nat.cast_ofNat,← Int.cast_natCast,Int.natAbs_of_nonneg w.num_pos.le,
    mul_left_comm w.C,Rat.mul_den_eq_num]

def note (q : Nat.Primes) := (w.R (loc q (frob q))).trace

lemma omega_day {q : Nat.Primes} (ne : q ≠ trio) (day : clearDay r q) :
    ω q = 1 := by
  rw [← cycl₁_frob ne.symm,← r.det_rho]
  rw [clearDay] at day
  rw [day,Matrix.det_one,map_one]

private lemma rpower (g : GQ) : ∃ n : ℕ, n > 0 ∧ w.R g ^ n = 1 := by
  obtain ⟨n,h,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_iff_isUnit.mpr
    ((Group.isUnit g).map r.rho))
  exact ⟨n,h,by rw [← map_pow,w.tiara.ker,map_pow,e]⟩

private lemma star_cancel {z} (h : Spark z) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.norm]
  simp

lemma solo :
    ∀ᶠ q : Nat.Primes in cofinite, w.note q = ω q * conj (w.note q) ∧
    ∀ n : ℕ, w.E.coeff (q.val * n) =
      w.note q * w.E.coeff n - ω q * pushCoeff q.val w.E.coeff n := by
  filter_upwards [w.hears,show ∀ᶠ q in cofinite, q ≠ trio by simp] with q p ne
  obtain ⟨x,y,hx,hy,a,b,h⟩ := roundPair _ (w.rpower (loc q (frob q)))
  rw [w.tiara.det,cycl₁_frob ne.symm] at b
  rw [note,← a,← b]
  constructor
  · rw [map_add]
    linear_combination - y * star_cancel hx - x * star_cancel hy
  exact w.E.pair_rec q hx.norm.le hy.norm.le (fun _ ↦ by rw [p,map_pow,h])

lemma good : GoodDoff w.E.coeff (fun q ↦ (w.S (loc q (frob q))).trace) := by
  refine ⟨w.E.coeff_one,?_,?_⟩
  · let sub : Subring (QL trio) :=
      { carrier := {x | ‖x‖ ≤ 1}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun x y ↦ (IsUltrametricDist.norm_add_le_max ..).trans (max_le x y)
        mul_mem' := fun x y ↦ by
          rw [Set.mem_ofPred_eq,norm_mul]
          exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right x (norm_nonneg _) y
        neg_mem' := by simp }
    refine Echo.coeff_integral w.organic (sub.comap (beam trio)) ?_
    rintro z ⟨n,h,e⟩
    change ‖beam trio z‖ ≤ 1
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) h.ne', ← norm_pow,← map_pow,e]
    simp
  · filter_upwards [w.solo] with q h n _
    rw [h.2,note,← w.trace,AlgEquiv.symm_apply_apply,pushCoeff]
    split <;> simp

lemma plays_none : Plays w.E w.R (1 : DirichletCharacter ℂ 1) := by
  filter_upwards [w.hears] with q h k
  rw [h,map_pow]
  rw [show (q : ZMod 1) = 1 from Subsingleton.elim ..,map_one,one_pow,one_mul]

open Echo in
lemma plays_scarf {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    Plays (twist (scarf χ) w.E) w.R χ := by
  filter_upwards [w.hears] with q h k
  rw [twist_apply,h,map_pow,scarf_apply,
    show ppn (q,k) = q.val ^ k.val from rfl,Nat.cast_pow,map_pow]
