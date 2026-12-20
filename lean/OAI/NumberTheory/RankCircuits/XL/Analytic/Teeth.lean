module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Stout

/-!
# Teeth

Extract the metric tree coordinates used at q. Up to tame level factors,
use T ↦ x(A+T)−x(A), where x is Weierstrass x in suitable units,
A is auxiliary torsion prime to q.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

lemma dewdrop_zero (N : ℕ) [NeZero N] : dewdrop (0 : Col N) = 0 := by
  simp [dewdrop]

lemma gauss_ratio_dew [Weighted] {N} [NeZero N] {P Q R S : Col N} {v q}
    (hv : Reduces v q) (hP : Stout q P) (hQ : Stout q Q)
    (h : Stout q (P+Q)) (d : Pair q R S) :
    gaussV v (ratio P Q R S) = v (dewdrop (P-Q)) := by
  by_cases e : P = Q
  · rw [e, ratio_self, sub_self, dewdrop_zero, map_zero, map_zero]
  have a : Apart P Q := ⟨hP.ne, hQ.ne, h.ne, sub_ne_zero.mpr e⟩
  rw [gauss_ratio hv.nonarch a d.apart, d.bead_unit hv, div_one, bead,
    hP.unit hv, hQ.unit hv, h.unit hv]
  simp

def rootCol (q : Primes) (n : ℕ) : ℤ_[q] × ℤ_[q] →+ Col (q.val ^ n) :=
  AddMonoidHom.prodMap (Auto.residue q n).toAddMonoidHom (Auto.residue q n).toAddMonoidHom

lemma sail_rootCol (q : Primes) (n : ℕ) (k) (T) :
    sail k (rootCol q n T) = rootCol q n (column (k q) T) := by
  rw [sail,KA.res_prime_power]
  ext <;> simp [rootCol, spin_fst, spin_snd, column, Kq.res]

lemma rootCol_step (q : Primes) (n : ℕ) (T) :
    rootCol q (n+1) (q.val • T) =
      hoist (pow_dvd_pow q.val (Nat.le_succ n)) (rootCol q n T) := by
  have e : rootCol q n T =
      lower (pow_dvd_pow q.val (Nat.le_succ n)) (rootCol q (n+1) T) :=
    (Prod.ext (castHom_residue q (Nat.le_succ n) _) (castHom_residue q (Nat.le_succ n) _)).symm
  have d : q.val ^ (n+1) / q.val ^ n = q.val := by
    rw [pow_succ,Nat.mul_div_cancel_left _ (pow_pos q.prop.pos n)]
  rw [map_nsmul,e,hoist_lower,d]

lemma col_blend {b} [NeZero b] {q : Primes} (hq : ¬ q.val ∣ b) (n : ℕ)
    {P : Col b} (hP : P ≠ 0) (T : Col (q.val^n)) :
    Stout q (hoist (dvd_mul_right b (q.val ^ n)) P + hoist (dvd_mul_left _ b) T) := by
  refine ⟨b, q.val^n, hq, ?_⟩
  rw [smul_add, ← map_nsmul, ← map_nsmul, col_kill T, map_zero, add_zero,
    ← map_nsmul, col_kill, map_zero]
  refine ⟨rfl, hoist_ne _ (fun e => hP ?_)⟩
  have g := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (col_kill P))
  rwa [((q.prop.coprime_iff_not_dvd.mpr hq).pow_left n).gcd_eq_one,
    addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at g

variable {b : ℕ} [NeZero b] {q : Primes}

lemma teeth (n : ℕ) (T) :
    tooth b q n T = ratio
      (hoist (dvd_mul_right b (q.val ^ n)) (east b) + hoist (dvd_mul_left _ b) (rootCol q n T))
      (hoist (dvd_mul_right ..) (east b))
      (hoist (dvd_mul_right ..) (north b))
      (hoist (dvd_mul_right ..) (east b)) := by
  rw [tooth,stopDelta_eq]
  simp only [enlarge_eq (dvd_mul_right b (q.val ^ n)),
    enlarge_eq (dvd_mul_left (q.val^n) b)]
  rfl

lemma teeth_zero (n : ℕ) : tooth b q n 0 = 0 := by
  rw [teeth,map_zero,map_zero,add_zero,ratio_self]

lemma teeth_step (n : ℕ) (T) : tooth b q (n+1) (q.val • T) = tooth b q n T := by
  have d := Nat.mul_dvd_mul_left b (pow_dvd_pow q.val (Nat.le_succ n))
  rw [teeth,teeth]
  conv_rhs => rw [← ratio_hoist d]
  simp only [rootCol_step,map_add,hoist_trans]

variable [Weighted] (hb : Pedestal b) (hq : ¬ q.val ∣ b)
include hb hq

lemma teeth_mem (n : ℕ) {K} (hK : HasRoots K (b * q.val ^ n)) (T) :
    tooth b q n T ∈ fiber (b * q.val ^ n) K := by
  rw [teeth]
  have hs := apart_std hb.large
  have d := hs.symm.lift (dvd_mul_right b (q.val ^ n))
  exact ratio_mem hK (col_blend hq _ hs.left _).ne d.right d

lemma teeth_action (n : ℕ) (T) {a : CX} {k} (ha : a.ga = ig k)
    (hk : k ∈ (Level.full b).ka) :
    a • tooth b q n T = tooth b q n (column (k q) T) := by
  have hs := apart_std hb.large
  have d := hs.symm.lift (dvd_mul_right b (q.val ^ n))
  rw [teeth,smul_ratio ha (col_blend hq _ hs.left _).ne d.right d,teeth,
    map_add,sail_level_hoist hk,sail_hoist,sail_rootCol,sail_level_hoist hk]

lemma teeth_pair (n : ℕ) (S T) :
    ∃ P Q R D : Col (b * q.val ^ n), Stout q P ∧ Stout q Q ∧ Stout q (P+Q) ∧
      Pair q R D ∧
      P-Q = hoist (dvd_mul_left _ b) (rootCol q n (S-T)) ∧
      tooth b q n S - tooth b q n T = ratio P Q R D := by
  have hs := apart_std hb.large
  have d := (hs.symm.tame hq).lift (dvd_mul_right b (q.val ^ n))
  have hP := col_blend hq n hs.left (rootCol q n S)
  have hQ := col_blend hq n hs.left (rootCol q n T)
  rw [teeth,teeth]
  refine ⟨_,_,_,_,hP,hQ,?_,d,?_,sub_ratio hP.ne hQ.ne d.right.ne d.apart⟩
  · rw [add_add_add_comm, ← map_add, ← map_add]
    exact col_blend hq _ (east_add hb.large) _
  · rw [map_sub,map_sub,add_sub_add_left_eq_sub]

lemma teeth_unit (n : ℕ) (S T) (h : dew q n (S - T) ≠ 0)
    {w} (hw : XPlace w) (hc : ¬ Cusp w) :
    w (tooth b q n S - tooth b q n T) = 1 := by
  obtain ⟨P,Q,_,_,hP,hQ,hs,d,f,e⟩ := teeth_pair hb hq n S T
  rw [e]
  refine (bright_ratio ⟨hP.ne,hQ.ne,hs.ne,?_⟩ d.apart).inside hw hc
  rw [f]
  apply hoist_ne
  intro g
  apply h
  change dewdrop (rootCol q n (S-T)) = 0
  rw [g,dewdrop_zero]

lemma teeth_action_gauss {v} (hv : Reduces v q) (n : ℕ) (S T)
    {a : CX} {k} (ha : a.ga = ig k) :
    gaussV v (a • (tooth b q n S - tooth b q n T)) =
      v (dew q n (column (k q) (S - T))) := by
  obtain ⟨P,Q,_,_,hP,hQ,hs,d,f,e⟩ := teeth_pair hb hq n S T
  have g : Stout q (sail k P + sail k Q) := by rw [← map_add]; exact hs.rotate _
  rw [e, smul_ratio ha hP.ne hQ.ne d.apart,
    gauss_ratio_dew hv (hP.rotate _) (hQ.rotate _) g (d.rotate _),
    ← map_sub, f, sail_hoist, sail_rootCol, dewdrop_hoist]
  rfl

lemma teeth_gauss {v} (hv : Reduces v q) (n : ℕ) (S T) :
    gaussV v (tooth b q n S - tooth b q n T) = v (dew q n (S-T)) := by
  obtain ⟨_,_,_,_,hP,hQ,hs,d,f,e⟩ := teeth_pair hb hq n S T
  rw [e, gauss_ratio_dew hv hP hQ hs d, f, dewdrop_hoist]
  rfl

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
