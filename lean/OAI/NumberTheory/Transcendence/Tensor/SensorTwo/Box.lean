module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.CharZero.Infinite
import OAI.NumberTheory.Transcendence.Shared.LinearNormalization

/-!
# Interpolation for arithmetic transfers

We use integral points on a box to propagate multiplicity of a probe
through polynomial parameters. The box width can be much smaller than
the probe degree. The cost, as a multiplicity fraction, is at most twice
the parameter degree divided by the box radius; importantly **independent
of the number of parameters**. We prove this essentially by univariate
interpolation: enlarging the box twofold is enough, and any new integral
point lies on a line with many old ones.

See `Vanish.box`. Also `Vanish.pull` for vanishing along polynomial
curves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open _root_.OAI.NumberTheory.Transcendence.Tensor.Dual Polynomial
variable {I K R σ : Type*} [Finite I] [Field K] [CommRing R] {n : ℕ}

/-- Pair vanishing in all directions. -/
def Vanish (f : (Fin n → I) → ℤ) (θ : ℝ) (a : I → R) : Prop :=
  ∀ b, PairVanishes f θ a b

variable {f : (Fin n → I) → ℤ} {θ θ' : ℝ}

lemma Vanish.mono {a : I → R} (h : Vanish f θ a) (hle : θ' ≤ θ) :
    Vanish f θ' a := fun b => (h b).mono hle

lemma Vanish.map [Infinite K] {a : I → K} (h : Vanish f θ a) (φ : K →+* R) :
    Vanish f θ (φ ∘ a) := by
  intro b
  have hv : PairVanishes f θ (MvPolynomial.C ∘ a) (MvPolynomial.X (σ := I)) := by
    apply PairVanishes.of_grid _ (fun _ => Set.infinite_univ)
    intro x _
    simpa [Function.comp_def] using h x
  simpa [Function.comp_def] using hv.map (MvPolynomial.eval₂Hom φ b)

private lemma dot_dvd {a b : I → R} (h : PairVanishes f θ a b)
    (r : R) (m : ℕ) (hm : ∀ k : ℕ, k < m → (k : ℝ) ≤ θ*n) :
    r^m ∣ splitDot f 0 (a + r • b) 0 := by
  rw [splitDot_add]
  refine Finset.dvd_sum (fun k _ => ?_)
  rw [splitDot_smul_right]
  rcases lt_or_ge k m with hlt | hge
  · rw [h k (hm k hlt), mul_zero]
    exact dvd_zero _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hge) _

omit [Finite I] in
private lemma local_expansion (z : I → K[X]) (t : K) :
    ∃ b, z = C ∘ (evalRingHom t ∘ z) + (X - C t) • b := by
  have h (i) : X - C t ∣ z i - C ((z i).eval t) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot]
  choose b hb using h
  exact ⟨b, funext (fun i => (sub_eq_iff_eq_add'.mp (hb i)))⟩

/-- Pull back pair vanishing along a polynomial map. -/
lemma Vanish.pull [Infinite K] {J : Type*} [Finite J] {d : ℕ} (g : (Fin d → J) → ℤ)
    (P : (J → K) → I → K)
    (heq : ∀ z, splitDot g 0 z 0 = splitDot f 0 (P z) 0)
    {z₀ : J → K} (h : ∀ z, PairVanishes f θ (P z₀) (P z))
    (hP : ∀ b : J → K, ∃ q : I → K[X], ∀ t, evalRingHom t ∘ q = P (z₀ + t • b))
    (hle : θ' * d ≤ θ * n) :
    Vanish g θ' z₀ := by
  intro b j hj
  obtain ⟨q, hq⟩ := hP b
  obtain ⟨r, hr⟩ := local_expansion q 0
  rw [hq] at hr
  simp only [zero_smul, add_zero, map_zero, sub_zero] at hr
  have hw : PairVanishes f θ (C ∘ P z₀) r := by
    intro k hk
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    change t ≠ 0 at ht
    have hv := ((h (z₀ + t • b)).add_base (-1)).smul_right t⁻¹
    rw [← hq, hr] at hv
    change evalRingHom t _ = 0
    rw [map_splitDot]
    convert hv k hk using 2 <;> funext <;> simp [ht]

  have hid : splitDot g 0 (C ∘ z₀ + (X : K[X]) • (C ∘ b)) 0 = splitDot f 0 q 0 := by
    apply Polynomial.funext
    intro t
    change evalRingHom t _ = evalRingHom t _
    rw [map_splitDot, map_splitDot, hq]
    convert heq (z₀ + t • b) using 2 <;> funext <;> simp
    exact mul_comm _ _
  rw [splitDot_eq_coeff, hid, hr]
  apply X_pow_dvd_iff.mp _ j (Nat.lt_succ_self j)
  exact dot_dvd hw X _ (fun k hk => (Nat.cast_le.mpr (Nat.le_of_lt_succ hk)).trans (hj.trans hle))

private lemma root_power [Infinite K] {z : I → K[X]} {t : K}
    (h : Vanish f θ (evalRingHom t ∘ z))
    (j m : ℕ) (hm : ∀ k : ℕ, k < j + m → (k : ℝ) ≤ θ*n)
    (b : I → K[X]) :
    (X - C t)^m ∣ splitDot f j z b := by
  let r := X - C t
  apply (mul_dvd_mul_iff_left (pow_ne_zero j (X_sub_C_ne_zero t))).mp
  change r^j * r^m ∣ r^j * splitDot f j z b
  rw [← pow_add, ← splitDot_smul_right, splitDot_eq_coeff]
  apply (C_dvd_iff_dvd_coeff _ _).mp _ j
  obtain ⟨u, hu⟩ := local_expansion z t
  rw [C_pow]
  let a := evalRingHom t ∘ z
  change z = C ∘ a + r • u at hu
  have e : C ∘ z + (X : (K[X])[X]) • (C ∘ (r • b)) =
      C.comp C ∘ a + C r • (C ∘ u + (X : (K[X])[X]) • (C ∘ b)) := by
    rw [hu]
    funext
    simp
    ring
  rw [e]
  exact dot_dvd (h.map (C.comp C) _) _ _ hm

private lemma dot_degree {z : I → K[X]} {d : ℕ}
    (hd : ∀ i, (z i).natDegree ≤ d) (j : ℕ) (b : I → K) :
    (splitDot f j z (C ∘ b)).natDegree ≤ n*d := by
  let := Fintype.ofFinite I
  rw [splitDot_sum]
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => natDegree_mul_le.trans ?_)
  rw [natDegree_intCast, zero_add, splitPower_sum_ite]
  refine natDegree_sum_le_of_forall_le _ _ (fun s _ => (natDegree_prod_le ..).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => d) (fun k _ => ?_)).trans (by simp)
  split
  · simp
  · exact hd _

private lemma small_degree_zero (q : K[X]) (s : Finset K) (m : ℕ)
    (h : q.natDegree < s.card * m)
    (hm : ∀ t ∈ s, (X - C t)^m ∣ q) :
    q = 0 := by
  by_contra hq
  apply h.not_ge
  have hcop : (s : Set K).Pairwise (Function.onFun IsCoprime (fun t => (X - C t)^m)) :=
    fun _ _ _ _ hne => (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow
  have le := natDegree_le_of_dvd (Finset.prod_dvd_of_coprime hcop hm) hq
  rw [natDegree_prod_of_monic _ _ (fun t _ => (monic_X_sub_C t).pow m)] at le
  simpa using le

/-- Along a degree-d line, S samples suffice at cost d/S. -/
lemma Vanish.line [Infinite K] (s : Finset K) (hs : 0 < s.card)
    {z : I → K[X]} {d : ℕ} (hd : ∀ i, (z i).natDegree ≤ d)
    (h : ∀ t ∈ s, Vanish f θ (evalRingHom t ∘ z))
    (t₀ : K) :
    Vanish f (θ - d/s.card) (evalRingHom t₀ ∘ z) := by
  intro b j hj
  suffices splitDot f j z (C ∘ b) = 0 by
    apply_fun evalRingHom t₀ at this
    rw [map_splitDot, map_zero] at this
    simpa [Function.comp_def] using this
  let a : ℝ := d / s.card * n
  apply small_degree_zero _ s (⌊a⌋₊ + 1)
  · apply (dot_degree hd j b).trans_lt
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    have ca : a = (n:ℝ) * d / s.card := by unfold a; ring
    apply (div_lt_iff₀' (by positivity : (0:ℝ) < s.card)).mp
    rw [← ca]
    exact Nat.lt_floor_add_one a
  · intro t ht
    refine root_power (h t ht) _ _ (fun k hk => ?_) _
    rw [sub_mul, show (d:ℝ) / s.card * n = a from rfl] at hj
    exact (Nat.cast_le.mpr (show k ≤ j + ⌊a⌋₊ by omega)).trans (by
      rw [Nat.cast_add]
      exact (add_le_add hj (Nat.floor_le (by unfold a; positivity))).trans (by simp))

open Shared.LinearNormalization (line natDegree_line_le)

private lemma eval_line (p : MvPolynomial σ K) (x y : σ → K) (t : K) :
    evalRingHom t (line p x y) = MvPolynomial.eval (fun i => x i + y i * t) p := by
  unfold line
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add q r h k => rw [map_add, map_add, map_add, h, k]
  | mul_X q i h =>
    rw [map_mul, map_mul, map_mul, h]
    simp

private lemma direction (W : ℕ) (x : ℤ) (h : |x| ≤ ((2*W : ℕ) : ℤ)) :
    ∃ y : ℤ, ∀ i : ℕ, W ≤ i → i < 2*W → |x + y * i| ≤ W := by
  rw [abs_le] at h
  by_cases hi : x > W
  · exact ⟨-1, by intros; rw [abs_le]; omega⟩
  by_cases lo : x < -(W:ℤ)
  · exact ⟨1, by intros; rw [abs_le]; omega⟩
  exact ⟨0, by intros; rw [abs_le]; omega⟩

variable [CharZero K] {z : I → MvPolynomial σ K} {d W : ℕ}

private lemma double_box (hd : ∀ i, (z i).totalDegree ≤ d) (hW : 0 < W)
    (h : ∀ x : σ → ℤ, (∀ i, |x i| ≤ W) →
      Vanish f θ (MvPolynomial.eval (fun i => (x i : K)) ∘ z))
    (x : σ → ℤ) (hx : ∀ i, |x i| ≤ ((2*W : ℕ) : ℤ)) :
    Vanish f (θ - d/W) (MvPolynomial.eval (fun i => (x i : K)) ∘ z) := by
  choose y hy using fun i => direction W (x i) (hx i)
  let p i := line (z i) (fun j => (x j : K)) (fun j => (y j : K))
  let s : Finset K := (Finset.Ico W (2*W)).map ⟨_, Nat.cast_injective⟩
  have cs : s.card = W := by simp [s]; omega
  have hd' (i) : (p i).natDegree ≤ d := (natDegree_line_le ..).trans (hd i)
  have hpt : ∀ t ∈ s, Vanish f θ (evalRingHom t ∘ p) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    convert h (fun i => x i + y i * n) (fun i => hy i n hn₁ hn₂) using 1
    funext
    simp only [Function.comp_apply, p, eval_line]
    push_cast
    rfl
  have hv := Vanish.line s (by omega) hd' hpt 0
  simp only [p, Function.comp_def, eval_line, mul_zero, add_zero, cs] at hv
  exact hv

private lemma iter_box (hd : ∀ i, (z i).totalDegree ≤ d) (hW : 0 < W)
    (h : ∀ x : σ → ℤ, (∀ i, |x i| ≤ W) →
      Vanish f (θ + 2*d/W) (MvPolynomial.eval (fun i => (x i : K)) ∘ z))
    (k : ℕ) (x : σ → ℤ) (hx : ∀ i, |x i| ≤ (W : ℤ) + k) :
    Vanish f θ (MvPolynomial.eval (fun i => (x i : K)) ∘ z) := by
  induction k generalizing W with
  | zero => exact (h x (by simpa using hx)).mono (le_add_of_nonneg_right (by positivity))
  | succ k ih =>
    apply ih (W := 2*W) (by omega)
    · intro y hy
      convert double_box hd hW h y hy using 1
      push_cast
      field_simp
      ring
    · intro i
      specialize hx i
      omega

/-- Small integer grid interpolation of multiplicity. -/
lemma Vanish.box [Finite σ] (hd : ∀ i, (z i).totalDegree ≤ d) (hW : 0 < W)
    (h : ∀ x : σ → ℤ, (∀ i, |x i| ≤ W) →
      Vanish f (θ + 2*d/W) (MvPolynomial.eval (fun i => (x i : K)) ∘ z))
    (x : σ → K) :
    Vanish f θ (MvPolynomial.eval x ∘ z) := by
  intro b
  have hpoly : PairVanishes f θ z (MvPolynomial.C ∘ b) := by
    apply PairVanishes.of_grid _ (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
    intro y hy
    choose u hu using hy
    rw [← funext hu]
    obtain ⟨k, hk⟩ := (Set.finite_range (fun i => (u i).natAbs)).bddAbove
    exact iter_box hd hW h k u (fun i => by
      have hle : (u i).natAbs ≤ k := hk ⟨i,rfl⟩
      rw [← Int.natCast_natAbs]
      omega) _
  simpa [Function.comp_def] using hpoly.map (MvPolynomial.eval x)

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
