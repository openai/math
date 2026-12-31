module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Cast
public import OAI.NumberTheory.Langlands.WeightMonodromy.Subfield

/-!
# Naturality of casts with integer scaling

Given a fixed additive map of integer rings (e.g. coefficient × inclusion), `onTile`
is the induced dual arrow on tiled rows. We show compatibility with cast arrows (in
particular, residue and projection). Main input: the additive map has controlled
house growth on tile displays.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

namespace Thick

open ArithmeticIntersections

open NumberField
open scoped Ac

variable {K L : GField} (p : Nat.Primes) (D : ℝ) (f : 𝓞 K →+ 𝓞 L)

lemma models_onTile : (tile K p D).Models (tile L p D) (onTile p D f)
    (fun j => tileAdd p D f j) :=
  ⟨_, tileRead_reps p D f, rfl⟩

lemma growth_map_literal :
    Growth (fun j x => f (literal K p D j x)) (max D 0) := by
  have hs : Speed (fun j => (tileModulus p D j : ℕ)) (max D 0) :=
    ⟨fun j => Nat.cast_pos.mpr (tileModulus p D j).pos, tendsto_tileModulus p D⟩
  let b := RingOfIntegers.basis K
  let C := ∑ i, house (f (b i) : L)
  refine ⟨_, hs.const_mul (lt_max_of_lt_left (c := C) zero_lt_one), fun j x => ?_⟩
  rw [mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 C) (Nat.cast_nonneg _))
  change house (algebraMap (𝓞 L) L _) ≤ _ * ∑ i, house (f (b i) : L)
  dsimp only
  rw [← b.sum_repr (literal _ _ _ _ x), map_sum, map_sum, Finset.mul_sum]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_zsmul, map_zsmul, zsmul_eq_mul]
  refine (house_mul_le ..).trans (mul_le_mul_of_nonneg_right ?_ (house_nonneg _))
  rw [house_intCast]
  apply Int.cast_le.mpr
  obtain ⟨h₁,h₂⟩ := OKMod.rep_bound (n := tileModulus p D j) x i
  change |OKMod.coord K _ i| ≤ _
  unfold literal
  exact abs_le.mpr ⟨by omega, by omega⟩

lemma onTile_castDual (a : Port K) (b : Port L)
    (g : (j : ℕ) → a.cell j →+ b.cell j)
    (h : ∀ j x, g j (a.red j x) = b.red j (f x))
    (m : ℕ → ℕ) :
    castDual L p D b (fun j => m j) ≫ₐ onTile p D f =
      a.move b g ≫ₐ castDual K p D a (fun j => m j) := by
  apply ((models_onTile ..).comp (models_castDual ..)).eq_of_tiny
    ((models_castDual ..).comp (a.models_move b g))
  have hf := growth_map_literal p D f
  rw [← tile_width L p D] at hf
  apply (tileDisplay L p D).tiny_redisplay hf (fun j z => b.red j (m j * z))
  intro j x
  rw [h, ← tileAdd_red, red_literal, mul_sub, map_sub,
    ← nsmul_eq_mul _ (literal K p D j x), map_nsmul, nsmul_eq_mul]
  rfl

lemma onTile_residue (a : Port K) (b : Port L)
    (g : (j : ℕ) → a.cell j →+ b.cell j)
    (h : ∀ j x, g j (a.red j x) = b.red j (f x)) :
    residue L p D b ≫ₐ onTile p D f =
      a.move b g ≫ₐ residue K p D a := by
  simpa only [residue, Nat.cast_one] using onTile_castDual p D f a b g h (fun _ => 1)

lemma onTile_project (D' : ℝ) (δ : Digits) :
    onTile p D f ≫ₐ project K p D D' δ =
      project L p D D' δ ≫ₐ onTile p D' f :=
  (onTile_castDual p D' f _ _ _ (tileAdd_red p D f) δ.factor).symm

end Thick
end OAI.NumberTheory.Langlands.WeightMonodromy
