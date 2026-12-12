module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.Fourier
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid
import OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde

/-!
# Finite-place interpolation of Laurent coefficients

Choose an infinite sequence of roots of unity with distinct reductions at
the given finite place. A product of free ultrafilters along the coordinate
axes ensures that each member set contains a grid of nodes of any prescribed
size. Tensor-product Lagrange interpolation on these grids recovers Laurent
coefficients with weights of absolute value at most one.

The interpolation uses the Vandermonde bounds and the roots-of-unity
coefficient formula from the shared polynomial development.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent
open OAI.NumberTheory.Transcendence.Schanuel Places Filter

variable (v : FinitePlace)

noncomputable section

section Sequence
open Polynomial

private lemma abv_tor {x : ℂˣ} (hx : IsOfFinOrder x) : v.abv x = 1 := by
  obtain ⟨n,hn,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) hn.ne', ← map_pow,
    ← Units.val_pow_eq_pow_val, hx]
  exact map_one _

/-- Every monic polynomial has absolute value at least one at some root of unity. -/
private lemma monic_torsion {p : Polynomial ℂ} (hp : p.Monic) :
    ∃ x : ℂˣ, IsOfFinOrder x ∧ 1 ≤ v.abv (p.eval x) := by
  obtain ⟨n,hn,hv⟩ : ∃ n, p.natDegree < n ∧ 1 ≤ v.abv n := by
    by_cases h : 1 ≤ v.abv (p.natDegree + 1)
    · exact ⟨_, Nat.lt_succ_self _, by simp [h]⟩
    refine ⟨p.natDegree + 1 + 1, by omega, ?_⟩
    have hlt : v.abv ((p.natDegree : ℂ) + 1) < v.abv 1 := by
      rw [map_one]
      exact lt_of_not_ge h
    rw [Nat.cast_succ, Nat.cast_succ, v.nonarch.add_eq_right_of_lt v.abv.map_neg hlt, map_one]
  have : NeZero n := ⟨by omega⟩
  let _ := Fintype.ofFinite (rootsOfUnity n ℂ)
  have e := Polynomial.sum_roots_extract hn hn
  rw [coeff_natDegree, hp.leadingCoeff, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity] at e
  rw [← e] at hv
  obtain ⟨x, _, hx⟩ := (Finset.le_sup'_iff _).mp
    (hv.trans (v.nonarch.apply_sum_le_sup Finset.univ_nonempty))
  have ht : IsOfFinOrder x.val :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos _, x.property⟩
  exact ⟨x.val, ht, by simpa [abv_tor v ht] using hx⟩

private lemma sequence :
    ∃ x : ℕ → ℂˣ, (∀ n, IsOfFinOrder (x n)) ∧
      Pairwise (fun i j => 1 ≤ v.abv ((x i : ℂ) - x j)) := by
  classical
  let r (x y : ℂˣ) := 1 ≤ v.abv ((x : ℂ) - y)
  have : Std.Symm r := ⟨fun x y h => by
    dsimp [r]
    rwa [← neg_sub, AbsoluteValue.map_neg]⟩
  refine exists_seq_of_forall_finset_exists' _ r fun s hs => ?_
  obtain ⟨y,ht,hy⟩ := monic_torsion v (monic_prod_X_sub_C Units.val s)
  rw [eval_prod, map_prod] at hy
  simp only [eval_sub, eval_X, Polynomial.eval_C] at hy
  refine ⟨y, ht, fun x hx => ?_⟩
  rw [← Finset.mul_prod_erase _ _ hx] at hy
  dsimp [r]
  rw [← neg_sub, AbsoluteValue.map_neg]
  refine hy.trans (mul_le_of_le_one_right (v.abv.nonneg _) ?_)
  refine Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) fun z hz => ?_
  rw [sub_eq_add_neg]
  refine (v.nonarch ..).trans ?_
  simp [abv_tor v ht, abv_tor v (hs z (Finset.mem_of_mem_erase hz))]

end Sequence

variable {I : Type}

/-- Iterate one free ultrafilter per coordinate so that each member set
contains a grid of any prescribed size on the selected axes. -/
private lemma gridUF (s : Finset I) :
    ∃ F : Ultrafilter (I → ℕ), ∀ m : ℕ,
      ∀ P : (I → ℕ) → Prop, (∀ᶠ v in F, P v) →
      ∃ z : I → Fin m → ℕ,
        (∀ i ∈ s, Function.Injective (z i)) ∧
        ∀ j : I → Fin m, P (fun i => z i (j i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨pure (fun _ => 0), fun _ _ h => ⟨fun _ _ => 0, by simp, fun _ => h⟩⟩
  | insert i s _ ih =>
    obtain ⟨F,hF⟩ := ih
    let put (b : ℕ) (x : I → ℕ) (i' : I) := if i' = i then b else x i'
    refine ⟨(hyperfilter ℕ).bind (fun b => F.map (put b)), fun m P h => ?_⟩
    let a := {b | ∀ᶠ x in F, P (put b x)}
    have ai : a.Infinite := fun hf => hf.notMem_hyperfilter h
    let z (k : Fin m) := (ai.natEmbedding a k).val
    have zi : Function.Injective z :=
      Subtype.val_injective.comp ((ai.natEmbedding a).injective.comp Fin.val_injective)
    have zg : ∀ᶠ x in F, ∀ k, P (put (z k) x) := eventually_all.mpr fun k =>
      (ai.natEmbedding a k).property
    obtain ⟨y,yi,yg⟩ := hF m _ zg
    refine ⟨fun i' => if i' = i then z else y i', ?_, ?_⟩
    · intro i' hi'
      dsimp only
      split
      · exact zi
      · rename_i hne
        exact yi i' ((Finset.mem_insert.mp hi').resolve_left hne)
    · intro j
      convert yg j (j i) using 1
      funext i'
      by_cases e : i' = i <;> simp [put,e]

section Axis
variable {d : ℕ}

private abbrev Degree (d : ℕ) := Fin (2*d+1)

private def index (d : ℕ) (a : ℤ) : Degree d :=
  ⟨min (d+a).toNat (2*d), by omega⟩

private lemma index_val {a : ℤ} (ha : a.natAbs ≤ d) :
    ((index d a).val : ℤ) = d+a := by
  unfold index
  simp only
  omega

private def Distinct (x : Degree d → ℂˣ) : Prop :=
  Pairwise (fun j k => 1 ≤ v.abv ((x j : ℂ) - x k))

private def lag (x : Degree d → ℂˣ) (a : ℤ) (j : Degree d) : ℂ :=
  Grid.lagrange (2*d+1) (fun j => (x j : ℂ)) (index d a) j * (x j : ℂ) ^ d

private lemma lag_bound {x : Degree d → ℂˣ} (hx : Distinct v x)
    (hu : ∀ j, v.abv (x j) = 1) (a : ℤ) (j : Degree d) :
    v.abv (lag x a j) ≤ 1 := by
  have h (x y : ℂ) : v.abv (x - y) ≤ 1 * max (v.abv x) (v.abv y) := by
    simpa [sub_eq_add_neg] using v.nonarch x (-y)
  unfold lag
  rw [map_mul, map_pow, hu, one_pow, mul_one]
  simpa using Grid.abv_lagrange_le_exp h (C := 0) (h := 0) (b := 0)
    (z := fun j => (x j : ℂ)) (by simp) le_rfl (by simp [hu])
    (fun _ _ h => by simpa using hx h) (index d a) j

private lemma lag_dot {x : Degree d → ℂˣ} (hx : Distinct v x)
    {a b : ℤ} (ha : a.natAbs ≤ d) (hb : b.natAbs ≤ d) :
    ∑ j, lag x a j * (x j : ℂ) ^ b = if a = b then 1 else 0 := by
  have hi : Function.Injective (fun j => (x j : ℂ)) := by
    intro j k e
    dsimp only at e
    by_contra h
    exact (not_le.mpr zero_lt_one) (by simpa [e] using hx h : (1 : ℝ) ≤ 0)
  have e : index d a = index d b ↔ a = b := by
    rw [Fin.ext_iff, ← Int.natCast_inj, index_val ha, index_val hb, add_right_inj]
  calc
    _ = (Grid.lagrange (2*d+1) (fun j => (x j : ℂ)) *
          Grid.vander (2*d+1) (fun j => (x j : ℂ))) (index d a) (index d b) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lag, mul_assoc, Grid.vander_apply, ← zpow_natCast, ← zpow_natCast, index_val hb,
        zpow_add₀ (x j).ne_zero]
    _ = _ := by
      rw [Grid.lagrange_mul_vander_of_le ((Fintype.card_fin _).ge) hi,
        Matrix.one_apply, if_congr e rfl rfl]

end Axis

section Tensor
variable {d : ℕ}

private def tuple (x : I → Degree d → ℂˣ) (j : I → Degree d) (i : I) : ℂˣ := x i (j i)

variable [Fintype I]

private def weight (x : I → Degree d → ℂˣ) (a : I → ℤ) (j : I → Degree d) : ℂ :=
  ∏ i, lag (x i) (a i) (j i)

variable [DecidableEq I] {x : I → Degree d → ℂˣ}

private lemma weight_dot (hx : ∀ i, Distinct v (x i))
    {a b : I → ℤ} (ha : a ∈ box I d) (hb : b ∈ box I d) :
    ∑ j, weight x a j * powz (tuple x j) b = if a = b then 1 else 0 := by
  simp only [weight, tuple, powz, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => lag (x i) (a i) j * (x i j : ℂ) ^ b i)]
  simp_rw [lag_dot v (hx _) (mem_box.mp ha _) (mem_box.mp hb _)]
  by_cases e : a = b
  · simp [e]
  · rw [ite_eq_right e]
    obtain ⟨i,h⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right h)

private def tensorInterpolationGrid (hx : ∀ i, Distinct v (x i)) (hu : ∀ i j, v.abv (x i j) = 1) :
    InterpolationGrid (.fin v) I d where
  J := I → Degree d
  card := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  u := tuple x
  unit := fun _ i => hu i _
  w := weight x
  bound _ _ := by
    rw [Place.abv_fin, Place.a_fin, mul_zero, neg_zero, Real.exp_zero, weight, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) fun i _ =>
      lag_bound v (hx i) (hu i) _ _
  extract {a} ha σ z {f} hf := by
    symm
    calc
      _ = ∑ j, ∑ b ∈ box I d, (weight x a j * powz (tuple x j) b) *
            ((powz z b : ℂ) * σ (f.coeff b)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_eq_sum _ _ _ hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [powz_mul, Units.val_mul]
        ring
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_eq_single_of_mem a ha]
        · rw [← Finset.sum_mul, weight_dot v hx ha ha, ite_eq_left rfl, one_mul]
        · intro b hb hne
          rw [← Finset.sum_mul, weight_dot v hx ha hb, ite_eq_right (Ne.symm hne), zero_mul]

end Tensor

/-- Every member of the ultrafilter contains interpolation nodes of any box degree. -/
public theorem exists_interpolationUltrafilter (v : FinitePlace) (I : Type) [Fintype I] :
    ∃ F : Ultrafilter (I → ℂˣ),
      (∀ᶠ z in F.toFilter, ∀ i, IsOfFinOrder (z i)) ∧
      (∀ᶠ z in F.toFilter, ∀ i, v.abv (z i) = 1) ∧
      ∀ (d : ℕ) {s : Set (I → ℂˣ)}, s ∈ F → ∃ n : InterpolationGrid (.fin v) I d, ∀ j, n.u j ∈ s := by
  classical
  obtain ⟨x,xt,xs⟩ := sequence v
  obtain ⟨F,hF⟩ := gridUF (I := I) Finset.univ
  refine ⟨F.map (fun z i => x (z i)), ?_, ?_, ?_⟩
  · change ∀ᶠ z in F.toFilter, ∀ i, IsOfFinOrder (x (z i))
    exact Eventually.of_forall fun _ _ => xt _
  · change ∀ᶠ z in F.toFilter, ∀ i, v.abv (x (z i)) = 1
    exact Eventually.of_forall fun _ _ => abv_tor v (xt _)
  · intro d s hs
    obtain ⟨y,yi,yg⟩ := hF (2*d+1) (fun z => (fun i => x (z i)) ∈ s) hs
    have h (i) : Distinct v (d := d) (x ∘ y i) :=
      fun _ _ h => xs ((yi i (Finset.mem_univ _)).ne h)
    exact ⟨tensorInterpolationGrid v h (fun _ _ => abv_tor v (xt _)), yg⟩

end
end OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent
