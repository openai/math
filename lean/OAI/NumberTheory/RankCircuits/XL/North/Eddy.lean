module
public import OAI.NumberTheory.RankCircuits.XL.North.Tide
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-! # Cyclotomic inertia -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

lemma primitive_dist_le {n : ℕ} (hn : n ≠ 0) {x y : QL p} (hx : IsPrimitiveRoot x n)
    (hy : y ^ n = 1) : ‖y-1‖ ≤ ‖x-1‖ := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨i,_,rfl⟩ := hx.eq_pow_of_pow_eq_one hy
  rw [← geom_sum_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by
    rw [norm_pow, norm_of_root p hn hx.pow_eq_one, one_pow]

open Polynomial

lemma primitive_norm_pow {n : ℕ} (hn : n ≠ 0) {z : QL p}
    (hz : IsPrimitiveRoot z ((p : ℕ)^n)) :
    ‖z - 1‖ ^ Nat.totient ((p : ℕ)^n) = ‖((p : ℕ) : QL p)‖ := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [← hz.card_primitiveRoots, ← eval_one_cyclotomic_prime_pow k,
      cyclotomic_eq_prod_X_sub_primitiveRoots hz, eval_prod, norm_prod, ← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro y hy
    rw [eval_sub, eval_X, eval_C, norm_sub_rev 1]
    have ne := pow_ne_zero (k+1) p.2.ne_zero
    replace hy := (mem_primitiveRoots (Nat.pos_of_ne_zero ne)).mp hy
    exact le_antisymm (primitive_dist_le p ne hy hz.pow_eq_one)
      (primitive_dist_le p ne hz hy.pow_eq_one)

lemma cycl_onto_mod (n : ℕ) (a : (ZMod ((p : ℕ)^n))ˣ) :
    ∃ g ∈ inertia p,
      PadicInt.toZModPow n (cycl p (loc p g) : ℤ_[p]) = a := by
  obtain rfl | hn := eq_or_ne n 0
  · have : Subsingleton (ZMod ((p : ℕ)^0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, Subgroup.one_mem _, Subsingleton.elim ..⟩
  let z := via p (zeta ((p : ℕ)^n))
  have hz : IsPrimitiveRoot z ((p : ℕ)^n) := via_primitive p (pow_ne_zero _ p.2.ne_zero)

  let f (a : (ZMod ((p : ℕ)^n))ˣ) := z ^ a.val.val - 1
  have h (g) (_ : g ∈ inertia p) : ∃ a, f a = g (z-1) := by
    rw [map_sub, map_one, cycl_pow_loc p p g hz.pow_eq_one]
    exact ⟨Units.map (PadicInt.toZModPow n).toMonoidHom (cycl p (loc p g)), rfl⟩
  obtain ⟨g,hg,e⟩ := fills_orbit (primitive_norm_pow p hn hz) f
    (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]) h a
  rw [map_sub, map_one, cycl_pow_loc p p g hz.pow_eq_one] at e
  exact ⟨g,hg,root_injective hz (sub_left_inj.mp e)⟩

lemma cycl_onto_inertia (x : ℤ_[p]ˣ) : ∃ g ∈ inertia p, cycl p (loc p g) = x := by
  let T (n : ℕ) := {g : inertia p |
    PadicInt.toZModPow n (cycl p (loc p g) : ℤ_[p]) = PadicInt.toZModPow n (x : ℤ_[p])}
  have hc (n) : IsClosed (T n) := isClosed_eq ((continuous_toZModPow n).comp
    (Units.continuous_val.comp ((continuous_cycl p).comp ((continuous_loc p).comp continuous_subtype_val))))
    continuous_const
  have hm : Antitone T := by
    intro m n d g (hg : _ = _)
    show _ = _
    rw [← PadicInt.cast_toZModPow m n d,hg,PadicInt.cast_toZModPow m n d]

  have hne (n) : (T n).Nonempty := by
    obtain ⟨g,hg,e⟩ := cycl_onto_mod p n (Units.map (PadicInt.toZModPow n).toMonoidHom x)
    exact ⟨⟨g,hg⟩,e⟩
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hm.directed_ge
    hne (fun i => (hc i).isCompact) hc
  exact ⟨g,g.2, Units.ext (PadicInt.ext_of_toZModPow.mp (Set.mem_iInter.mp hg))⟩

lemma small_root_p_one {z : QL p} (hz : z ^ (p : ℕ) = 1) : small p z = 1 := by
  apply frobenius_inj (kL p) p
  rw [map_one, frobenius_def, ← small_pow, hz, small_one]

lemma cycl₁_hue {z : QL p} (hz : IsPrimitiveRoot z p) (g : GLoc p) :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p g) : ZMod p) = hue p g (z - 1) := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one p.2.one_lt)
  let a := (cycl₁ p (loc p g) : ZMod p)
  have he : g (z-1) / (z-1) = ∑ i ∈ Finset.range a.val, z^i := by
    rw [div_eq_iff hn, map_sub, map_one, geom_sum_mul, cycl₁_pow_loc p p g hz.pow_eq_one]

  let Z := OL.mk z (norm_of_root p p.2.ne_zero hz.pow_eq_one).le
  have ze : (Z : QL p) = z := OL.coe_mk ..
  have redZ : red p Z = 1 := by rw [← small_coe, ze, small_root_p_one p hz.pow_eq_one]
  rw [hue, he, ← ze]
  simp only [← map_pow, ← map_sum]
  rw [small_coe]
  simp only [map_sum,map_pow,redZ,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [← map_natCast (algebraMap (ZMod p) (kL p)), ZMod.natCast_zmod_val]

lemma cycl₁_wild {g : GLoc p} (hg : g ∈ wild p) : cycl₁ p (loc p g) = 1 := by
  have hz := via_primitive p p.2.ne_zero
  refine Units.ext ((algebraMap (ZMod p) (kL p)).injective ?_)
  rw [Units.val_one,map_one,cycl₁_hue p hz]
  exact wild_iff_hue.mp hg _ (sub_ne_zero.mpr (hz.ne_one p.2.one_lt))

lemma cycl₁_inertia {g : GLoc p} (hg : g ∈ inertia p) :
    algebraMap (ZMod p) (kL p) (cycl₁ p (loc p g) : ZMod p) =
      small p (via p (zeta ((p : ℕ)-1))) ^ (tame p ((p : ℕ)-1) g).val := by
  have hz := via_primitive p p.2.ne_zero
  have hn : ¬(p : ℕ) ∣ (p : ℕ)-1 := by simpa using tame_degree p (d := 1) one_pos
  rw [cycl₁_hue p hz, hue_formula hg hn (m := 1), zpow_one]

  simpa [Nat.totient_prime p.2] using primitive_norm_pow p (n := 1) one_ne_zero
    (z := via p (zeta p)) (by simpa)

variable {p} {q : Nat.Primes}

lemma other_ndvd (ne : p ≠ q) (n : ℕ) : ¬(q : ℕ) ∣ (p : ℕ)^n :=
  fun hd => ne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp (q.2.dvd_of_dvd_pow hd))).symm)

lemma cycl_unram (ne : p ≠ q) {g : GLoc q} (hg : g ∈ inertia q) : cycl p (loc q g) = 1 := by
  refine Units.ext (cycl_ext p _ 1 fun n => ?_)
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  rw [map_one, root_one hz]
  apply (via q).injective
  rw [via_loc]
  exact inertia_root q hg (by rw [← map_pow,hz,map_one]) (other_ndvd ne n)

lemma Froben.cycl_action {g : GLoc q} (hg : Froben q g) (ne : p ≠ q) :
    (cycl p (loc q g) : ℤ_[p]) = (q : ℕ) := by
  refine cycl_ext p _ _ fun n => ?_
  have hz := (primitive_zeta (pow_ne_zero n p.2.ne_zero)).pow_eq_one
  apply (via q).injective
  rw [via_loc,map_natCast,root_nat hz,map_pow]
  exact hg.root_action (by rw [← map_pow,hz,map_one]) (other_ndvd ne n)

lemma cycl₁_unram (ne : p ≠ q) {g : GLoc q} (hg : g ∈ inertia q) : cycl₁ p (loc q g) = 1 := by
  ext
  rw [cycl₁_val, cycl_unram ne hg, Units.val_one, map_one, Units.val_one]

lemma cycl₁_onto_inertia (p : Nat.Primes) (x : (ZMod p)ˣ) :
    ∃ g ∈ inertia p, cycl₁ p (loc p g) = x := by
  obtain ⟨a,ha⟩ := ZMod.ringHom_surjective PadicInt.toZMod (x : ZMod p)
  have hu : IsUnit a := by
    by_contra h
    have hz : PadicInt.toZMod a = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact h
    exact x.ne_zero (ha.symm.trans hz)
  obtain ⟨g,hg,he⟩ := cycl_onto_inertia p hu.unit
  exact ⟨g,hg,Units.ext (by rw [cycl₁_val,he]; exact ha)⟩
