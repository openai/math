module

public import OAI.NumberTheory.ShaAV.Bridge.Pole
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole

/-!
# Normalized pole hyperplane

Postprocess root-of-unity avoidance. Keeping the evaluation at zero
exactly one costs one dependent coordinate; after coloring the
points by projected coordinates, avoidance again amounts to evaluating
a univariate polynomial at a root of unity.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC

variable {X : AV} {K L : Amb}

private def line (j : X.ι) (s : X.ι → ℂ) : X.ι → ℂ :=
  s + Pi.single j (1 - s ⬝ᵥ X.coord 0)

private lemma line_pole {j : X.ι} (hj : X.coord 0 j = 1) (hx : X.Rat K 0)
    (s : X.ι → ℂ) (hj' : s j = 0)
    (hs : ∀ i, s i ∈ K) (hb : ∀ (w : World) i, w.v (s i) ≤ 1) :
    MX.Pole X K (line j s) where
  mem i := by
    rw [line, Pi.add_apply, Pi.single_apply]
    refine K.add_mem (hs _) ?_
    split
    · exact K.sub_mem K.one_mem (K.sum_mem (fun i _ => K.mul_mem (hs i) (hx i)))
    · exact K.zero_mem
  zero := by rw [line, add_dotProduct, single_dotProduct, hj, mul_one]; ring
  bound w i := by
    have card : 1 ≤ (Fintype.card X.ι : ℝ) := by
      have : Nonempty X.ι := ⟨j⟩
      exact_mod_cast Fintype.card_pos (α := X.ι)
    have hd : w.v (s ⬝ᵥ X.coord 0) ≤ w.loss (Fintype.card X.ι) * X.size w 0 := by
      rw [← Finset.card_univ]
      refine w.v_sum _ _ (X.size_pos _ _).le ?_
      intro k _
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.v.nonneg _) (hb w k)).trans (X.le_size ..)
    rw [line, Pi.add_apply, Pi.single_apply]
    split
    · next he =>
        rw [he, hj', zero_add]
        refine (w.v_sub _ _).trans ?_
        rw [show w.loss (2 * ↑(Fintype.card X.ι)) =
          w.loss 2 * w.loss (Fintype.card X.ι) by cases w <;> simp, mul_assoc]
        exact mul_le_mul_of_nonneg_left (max_le (by mist only [card]) hd) (by mist only)
    · rw [add_zero]
      exact (hb w i).trans (by cases w <;> mist only [card])

private def colors (j : X.ι) (x : X) : Option X.ι → ℂ
  | none => X.coord x j
  | some i => X.coord x i - X.coord 0 i * X.coord x j

private lemma palette {j : X.ι} {x : X} (hz : X.Rat K 0) (hx : X.Rat K x) :
    ∀ i, colors j x i ∈ K
  | none => hx j
  | some i => K.sub_mem (hx i) (K.mul_mem (hz i) (hx j))

private def degree (X : AV) : Option X.ι → ℕ
  | none => 0
  | some i => (Fintype.equivFin _ i).val + 1

private def coeff (j : X.ι) (ζ : ℂ) (i : X.ι) : ℂ :=
  if i = j then 0 else ζ ^ degree X (some i)

private lemma eval_line {j : X.ι} (hj : X.coord 0 j = 1) (x : X) (ζ : ℂ) :
    line j (coeff j ζ) ⬝ᵥ X.coord x = ∑ i, ζ ^ degree X i * colors j x i := by
  rw [line, add_dotProduct, single_dotProduct, Fintype.sum_option,
    degree, pow_zero, one_mul, colors, sub_mul, one_mul,
    ← add_sub_assoc, add_sub_right_comm, add_comm]
  congr 1
  unfold dotProduct
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_sub, colors, coeff]
  split
  · next h => simp [h, hj]
  · rfl

private lemma size_le {j : X.ι} {x : X}
    {w : World} [Mist.Ultra w.v] {r : ℝ}
    (hz : X.size w 0 ≤ 1) (h : ∀ i, w.v (colors j x i) ≤ r) :
    X.size w x ≤ r := by
  have : Nonempty X.ι := ⟨j⟩
  refine w.sup_le_of_nonempty fun i => ?_
  have : X.coord x i = colors j x (some i) + X.coord 0 i * colors j x none :=
    (sub_add_cancel ..).symm
  rw [this]
  refine (w.v_add _ _).trans ?_
  rw [w.loss_ultra, one_mul, map_mul]
  exact max_le (h _) ((mul_le_of_le_one_left (w.v.nonneg _)
    ((X.le_size ..).trans hz)).trans (h none))

lemma plane [NumberField L] [IsGalois ℚ L] (d : X.Defined L)
    (T : Finset Nat.Primes) (Z : Set X) (hf : Z.Finite) (hr : ∀ x ∈ Z, X.Rat L x) (n : ℕ) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (b : X.ι → ℂ),
      L ≤ K ∧ MX.Pole X K b ∧ (∀ q ∈ T, Spec.Calm L K q) ∧
      ∀ q, q ∈ T ∨ ¬Unram K q → ∀ e : Pad q,
        LargeResidue K e n ∧
        (X.size (.fin e) 0 ≤ 1 → ∀ x ∈ Z,
          X.size (.fin e) x ≤ (World.fin e).v (b ⬝ᵥ X.coord x)) := by
  obtain ⟨j, hj, _⟩ := X.normalized 0
  have inj : Function.Injective (degree X) := by
    rintro (_ | i) (_ | k) h <;> simp [degree] at *
    exact (Fintype.equivFin _).injective (Fin.ext h)
  obtain ⟨K, _, _, ζ, le, mem, ⟨m, hm, eq⟩, calm, hv⟩ :=
    pole T _ (hf.image (colors j))
      (by rintro _ ⟨x, hx, rfl⟩; exact palette d.rat_zero (hr _ hx)) _ inj n
  refine ⟨K, inferInstance, inferInstance, line j (coeff j ζ), le, ?_, calm, ?_⟩
  · refine line_pole hj (d.rat_zero.mono le) _ (by simp [coeff]) ?_ ?_
    · intro i
      unfold coeff
      split
      · exact K.zero_mem
      · exact pow_mem mem _
    · intro w i
      have : w.v ζ ≤ 1 := by
        apply le_of_pow_le_pow_left₀ hm.ne' zero_le_one
        rw [← map_pow, eq, map_one, one_pow]
      unfold coeff
      split
      · simp
      · rw [map_pow]
        exact pow_le_one₀ (w.v.nonneg _) this
  · intro q hq e
    obtain ⟨hl, ha⟩ := hv q hq e
    refine ⟨hl, fun hz x hx => size_le (j := j) hz fun i => ?_⟩
    rw [eval_line hj]
    exact ha _ ⟨x, hx, rfl⟩ i

end SAV.Bridge
