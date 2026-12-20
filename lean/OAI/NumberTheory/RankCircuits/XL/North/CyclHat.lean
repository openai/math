module
public import OAI.NumberTheory.RankCircuits.XL.North.Axis
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hat
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Full cyclotomic character: action and image -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

open Auto
variable {n : ℕ} [NeZero n]

lemma cyclHat_exponent (g : GQ) (a : ZMod n)
    (ha : g (zeta n) = zeta n ^ a.val) :
    (UnitHat.res n (cyclHat g) : ZMod n) = a := by
  apply ZHat.cut_ext
  intro p
  rw [UnitHat.val_res, ZHat.cut_res]
  let m := (p : ℕ)^n.factorization p
  have hm : NeZero m := inferInstanceAs (NeZero ((p : ℕ)^_))
  have d : m ∣ n := Nat.ordProj_dvd ..
  change PadicInt.toZModPow _ (cycl p g : ℤ_[p]) = ZMod.castHom d (ZMod m) a
  have hz := primitive_zeta (NeZero.ne m)
  apply root_injective hz
  dsimp only
  rw [root_cast hz.pow_eq_one, ← cycl_pow p g hz.pow_eq_one]
  have hc : zeta n ^ (n/m) = zeta m := by
    simpa only [Nat.div_mul_cancel d] using
      zeta_pow (Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) d) (NeZero.pos _)).ne' m
  rw [← hc, map_pow, ha, pow_right_comm]

lemma cyclHat_zeta (g : GQ) (n : ℕ) [NeZero n] :
    g (zeta n) = zeta n ^ (UnitHat.res n (cyclHat g) : ZMod n).val := by
  have hz := primitive_zeta (NeZero.ne n)
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one
    (show g (zeta n) ^ n = 1 by rw [← map_pow, hz.pow_eq_one, map_one])
  have hc : g (zeta n) = zeta n ^ (i : ZMod n).val := by rw [root_nat hz.pow_eq_one,hi]
  rw [cyclHat_exponent g _ hc]
  exact hc

lemma cyclHat_pow (g : GQ) {x : QB} (hx : x ^ n = 1) :
    g x = x ^ (UnitHat.res n (cyclHat g) : ZMod n).val := by
  obtain ⟨i,_,rfl⟩ := (primitive_zeta (NeZero.ne n)).eq_pow_of_pow_eq_one hx
  rw [map_pow, cyclHat_zeta, pow_right_comm]

lemma cyclHat_pow_complex (g : Gal(ℂ/ℚ)) {x : ℂ} (hx : x ^ n = 1) :
    g x = x ^ (UnitHat.res n (cyclHat (resC g)) : ZMod n).val := by
  obtain ⟨i,_,rfl⟩ := ((primitive_zeta (NeZero.ne n)).map_of_injective arch.injective).eq_pow_of_pow_eq_one hx
  rw [map_pow, ← arch_resC, cyclHat_zeta, map_pow, pow_right_comm]

lemma cyclHat_pow_loc (p : Nat.Primes) (g : GLoc p) {x : QL p} (hx : x ^ n = 1) :
    g x = x ^ (UnitHat.res n (cyclHat (loc p g)) : ZMod n).val := by
  obtain ⟨i,_,rfl⟩ := (via_primitive p (NeZero.ne n)).eq_pow_of_pow_eq_one hx
  rw [map_pow, ← via_loc, cyclHat_zeta, map_pow, pow_right_comm]

open Polynomial in
lemma surjective_cyclHat_res : Surjective (fun g => UnitHat.res n (cyclHat g)) := by
  intro a
  have hz := primitive_zeta (NeZero.ne n)
  have hy := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have hir := cyclotomic.irreducible_rat (NeZero.pos n)
  obtain ⟨g,hg⟩ : ∃ g : GQ, g (zeta n) = zeta n ^ (a : ZMod n).val :=
    minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _) (by
      rw [← hy.minpoly_eq_cyclotomic_of_irreducible hir,
        hz.minpoly_eq_cyclotomic_of_irreducible hir, minpoly.aeval])
  exact ⟨g, Units.ext (cyclHat_exponent g _ hg)⟩

lemma surjective_cyclHat : Surjective cyclHat := by
  intro a
  let S (n : ℕ+) := {g | UnitHat.res n (cyclHat g) = UnitHat.res n a}
  have hc (n : ℕ+) : IsClosed (S n) :=
    isClosed_eq ((UnitHat.continuous_res _).comp continuous_cyclHat) continuous_const
  have hm (n m : ℕ+) (d : (n : ℕ) ∣ m) : S m ⊆ S n := by
    intro g (hg : _ = _)
    show _ = _
    rw [← UnitHat.cast_res d, hg, UnitHat.cast_res]
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun n m => ⟨n*m, hm _ _ (dvd_mul_right ..), hm _ _ (dvd_mul_left ..)⟩)
    (fun _ => surjective_cyclHat_res _)
    (fun n => (hc n).isCompact) hc
  exact ⟨g, UnitHat.ext_res fun n _ => Set.mem_iInter.mp hg ⟨n,NeZero.pos n⟩⟩
