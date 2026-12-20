module
public import OAI.NumberTheory.RankCircuits.Place.Residue
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Reduction of auxiliary roots of unity
-/

@[expose] public section
noncomputable section
namespace SAV

open OAI.NumberTheory.RankCircuits

lemma residue_primitive {q : Nat.Primes} (ζ : cpInt q) {n : ℕ}
    (hn : ¬q.val ∣ n) (hζ : IsPrimitiveRoot (ζ : Cp q) n) :
    IsPrimitiveRoot (cpRed q ζ) n := by
  have h : IsPrimitiveRoot ζ n := .of_map_of_injective
    (f := (cpInt q).subtype) hζ Subtype.val_injective
  refine ⟨by rw [← map_pow, h.pow_eq_one, map_one], fun m e => ?_⟩
  apply h.dvd_of_pow_eq_one m
  by_contra hne
  have hs := geom_sum_mul (ζ ^ m) n
  rw [pow_right_comm, h.pow_eq_one, one_pow, sub_self] at hs
  have hs0 := (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hne)
  apply hn
  have hs' := congrArg (cpRed q) hs0
  rw [← CharP.cast_eq_zero_iff (cpRes q) q.val]
  simpa [e] using hs'

lemma residue_order_ge {q : Nat.Primes} (ζ : cpInt q) {a b : ℕ}
    (ha : ¬q.val ∣ a) (hn : 0 < a * b) (hζ : IsPrimitiveRoot (ζ : Cp q) (a*b)) :
    a ≤ orderOf (cpRed q ζ) := by
  have h : IsPrimitiveRoot ((ζ : Cp q) ^ b) a := hζ.pow hn (Nat.mul_comm ..)
  have hr := (residue_primitive (ζ ^ b) ha h).eq_orderOf
  rw [hr, map_pow]
  refine Nat.le_of_dvd ?_ (orderOf_pow_dvd b)
  refine orderOf_pos_iff.mpr ?_
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hn, ?_⟩
  rw [← map_pow, show ζ ^ (a*b) = 1 from Subtype.ext hζ.pow_eq_one, map_one]

lemma residue_pow_sep {q : Nat.Primes} (ζ : cpInt q) {m n : ℕ}
    (hm : m < orderOf (cpRed q ζ)) (hn : n < orderOf (cpRed q ζ))
    (hne : m ≠ n) :
    ‖(ζ : Cp q) ^ m - (ζ : Cp q) ^ n‖ = 1 := by
  apply le_antisymm
  · exact (ζ ^ m - ζ ^ n : cpInt q).property
  · contrapose! hne
    apply pow_injOn_Iio_orderOf (x := cpRed q ζ) hm hn
    beta_reduce
    rw [← map_pow, ← map_pow, cpRed_eq]
    exact hne

lemma prim_norm {K : Type*} [NormedField K] {ζ : K} {n : ℕ} (hn : n ≠ 0)
    (hζ : IsPrimitiveRoot ζ n) : ‖ζ‖ = 1 := by
  apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp
  rw [← norm_pow, hζ.pow_eq_one, norm_one, one_pow]

end SAV
