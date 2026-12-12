module

public import OAI.NumberTheory.Transcendence.Tensor.Dual.NoisySpec
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Dual.Separation
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval

/-!
# Noisy variant of the multiplicity obstruction

This supplies probes to also cover paper 1's two-gate sensor theorem.
Differences vs. `Multiplicity`:

* Target a possibly noisy `P(z₀)`. Use the corresponding noisy price
  obstruction for some rotation/scaling of its power.
* `P` is a low-height homogeneous polynomial (the sensor network), and
  evaluations of `P` have moderate price.
* The mesh separation is on output coordinates, but allows Q-obstructions
  only in another subspace T (the moderate-price symmetric span). The
  integral probe's values on T's integral points are controlled.
* The probe pulled back to raw coordinates then has small height: use
  the coefficient vectors of `P(z)^n`, integral and in T.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Robust Filter
open scoped Classical

variable {I X : Type} {B g h : ℝ} {k n : ℕ}

/-! ## Polynomial coefficients -/

lemma HasForm.prod_fin (p : Fin n → (I → ℂ) → ℂ)
    (hp : ∀ i, HasForm (p i) k B) :
    HasForm (fun z => ∏ i, p i z) (k*n) (B*n) := by
  choose J _ a w hJ ha h using hp
  let e : Fin n × Fin k ≃ Fin (k*n) := (Equiv.prodComm ..).trans finProdFinEquiv
  let word (j : ∀ i, J i) (t : Fin n × Fin k) := w t.1 (j t.1) t.2
  refine ⟨∀ i, J i, inferInstance, fun j => ∏ i, a i (j i),
    fun j l => word j (e.symm l), ?_, ?_, ?_⟩
  · rw [Fintype.card_pi, Nat.cast_prod, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => Nat.cast_nonneg _) (fun i _ => hJ i)
  · intro j
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => ha ..)
  · intro z
    simp only [h]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib, Int.cast_prod,
      e.symm.prod_comp (fun t => z (word j t)), Fintype.prod_prod_type]

namespace NoisyProbe

/-- Expand a polynomial vector, using one word per monomial.
The coefficient vectors then belong to any complex subspace
containing the range. -/
lemma exists_coeff [Fintype I]
    (T : Submodule ℂ (X → ℂ)) (P : (I → ℂ) → X → ℂ)
    (hp : ∀ x, HasForm (fun z => P z x) k B)
    (hT : ∀ z, P z ∈ T) :
    ∃ c : (Fin k → I) → X → ℤ,
      (∀ i x, |(c i x : ℝ)| ≤ 2 ^ B) ∧
      (∀ i, (fun x => (c i x : ℂ)) ∈ T) ∧
      ∀ z, P z = ∑ i, tpow z k i • fun x => (c i x : ℂ) := by
  choose J _ a w hJ ha h using hp
  let L : ((Fin k → I) → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun d x => ∑ j, (a x j : ℂ) * d (w x j)
      map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum, mul_left_comm] }
  have eq (z) : P z = L (tpow z k) := funext fun x => h x z
  have sub : Submodule.span ℂ (Set.range fun z => tpow z k) ≤ T.comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    change L (tpow z k) ∈ T
    exact eq z ▸ hT z
  let m (i : Fin k → I) (z : I → ℂ) := tpow z k i
  choose r hr using fun t : Set.range m => t.property
  let rep := r ∘ Set.rangeFactorization m
  let d (i v) : ℂ := if rep v = i then 1 else 0
  let c (i x) := ∑ j, if rep (w x j) = i then a x j else 0
  have lc (i) : (fun x => (c i x : ℂ)) = L (d i) := by
    funext; simp [c, L, d]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i x
    refine LE.le.trans ?_ (hJ x)
    suffices |c i x| ≤ ∑ _j : J x, (1:ℤ) by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_one] at this
      exact_mod_cast this
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    split
    · exact ha x j
    · simp
  · intro i
    rw [lc]
    refine sub (IsSymmetric.mem_span_tpow ?_)
    intro σ v
    have e : rep (v ∘ σ) = rep v :=
      congrArg r (Subtype.ext (funext fun z => isSymmetric_tpow z k σ v))
    simp [d, e]
  · intro z
    rw [eq]
    simp only [lc, ← map_smul, ← map_sum]
    refine congrArg L (funext fun v => ?_)
    simp [d]
    exact (congrFun (hr (Set.rangeFactorization m v)) z).symm

/-- Pull back the integral probe. -/
lemma pullback [Fintype I] [Fintype X]
    (T : Submodule ℂ (X → ℂ)) (P : (I → ℂ) → X → ℂ)
    (hp : ∀ x, HasForm (fun z => P z x) k B)
    (hT : ∀ z, P z ∈ T)
    (f : X → ℤ) (r : X → ℝ) {H : ℝ} (hr : ∀ x, |r x| ≤ H)
    (agree : ∀ z : X → ℤ, (fun x => (z x : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = r ⬝ᵥ fun x => (z x : ℝ)) :
    ∃ F : (Fin k → I) → ℤ,
      (∀ i, |(F i : ℝ)| ≤ (Fintype.card X : ℝ) * (H * 2 ^ B)) ∧
      (∀ z, splitDot F 0 z z = (fun x => (f x : ℂ)) ⬝ᵥ P z) ∧
      (∀ z, splitDot F 0 z z = (fun x => (r x : ℂ)) ⬝ᵥ P z) := by
  obtain ⟨c, hc, hmem, he⟩ := exists_coeff T P hp hT
  let F i := f ⬝ᵥ c i
  have eq (u : X → ℂ)
      (hu : ∀ i, (F i : ℂ) = u ⬝ᵥ fun x => (c i x : ℂ)) (z) :
      splitDot F 0 z z = u ⬝ᵥ P z := by
    rw [he, splitDot_zero, dotProduct_sum]
    simp [dotProduct_smul, hu, mul_comm]
  refine ⟨F, ?_, eq _ ?_, eq _ ?_⟩
  · intro i
    unfold F
    rw [agree _ (hmem i), ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hr x) (hc i x) (abs_nonneg _) ((abs_nonneg _).trans (hr x))
  · simp [F, dotProduct]
  · intro i
    simpa [F, dotProduct] using congrArg Complex.ofReal (agree _ (hmem i))

/-! ## Mesh obstruction -/

def span (b : Book) (n : ℕ) (p : ℝ) :
    Submodule ℂ ((Fin n → b.Index) → ℂ) :=
  Submodule.span ℂ {Z | IsSymmetric Z ∧ TP (b.layout.pow n) Z (p*n)}

variable {b : Book}

lemma span_mono {p q : ℝ} (hpq : p ≤ q) : span b n p ≤ span b n q :=
  Submodule.span_mono fun _ h =>
    ⟨h.1, h.2.mono (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _))⟩

lemma tp_span (hw : Width b.layout.supp 100) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p Z, Z ∈ span b n p →
      TP (b.layout.pow n) Z ((p+ε)*n) := by
  filter_upwards [eventually_tp_span (I := b.Index) (S := Plane) hw.nonneg he] with n hn p Z h
  rw [add_mul]
  exact hn _ (b.layout.pow n) (hw.subset (b.layout.supp_pow n)) LinearMap.id
    _ _ (fun _ h => h.1) (fun _ h => h.2) _ h

lemma far [NoisyPrice] {U : b.Index → ℂ} (hU : Noisy b U)
    (hB : 100 ≤ B) (hb : (Nat.card b.Index : ℝ) ≤ 2 ^ B)
    (hg : 10^5 ≤ g) (hh : g ≤ h)
    {u v : ℕ} (hs : 10*u*(h+g/4) < v*(g/4)) :
    ∀ᶠ n : ℕ in atTop, ∃ c : ℂ, ¬ ∃ z d : (Fin n → b.Index) → ℤ,
      (fun i => (z i : ℂ)) ∈ span b n (b.cost-g/2) ∧
      (fun i => (d i : ℂ)) ∈ span b n (b.cost+h) ∧
      ∀ i, |(c * tpow U n i).re - (z i : ℝ) / (2^(u*n):ℤ) - (2^(v*n):ℤ) * (d i : ℝ)| ≤
        (2:ℝ)^(-2*B*n) := by
  filter_upwards [NoisyPrice.obstruction hU (by linarith) (by linarith) hs,
    tp_span hU.width (show 0 < g/4 by linarith)]
  rintro n ⟨c, hc⟩ tp
  refine ⟨c, ?_⟩
  rintro ⟨z, d, hz, hd, he⟩
  refine hc ⟨((2:ℂ)^(u*n))⁻¹ • (fun i => (z i : ℂ)),
    (2:ℂ)^(v*n) • (fun i => (d i : ℂ)), ?_, ?_, ?_, ?_, ?_⟩
  · rw [show b.cost - g/4 = b.cost-g/2 + g/4 by ring]
    exact tp _ _ (Submodule.smul_mem _ _ hz)
  · rw [← add_assoc]
    exact tp _ _ (Submodule.smul_mem _ _ hd)
  · exact fun i => ⟨z i, (div_eq_inv_mul ..).symm⟩
  · exact fun i => ⟨d i, rfl⟩
  · calc
      _ ≤ ∑ _i : Fin n → b.Index, (2:ℝ)^(-2*B*n) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := he i
        rw [← Real.norm_eq_abs, ← Complex.norm_real] at hi
        simpa [div_eq_inv_mul] using hi
      _ ≤ (2:ℝ)^(B*n) * 2^(-2*B*n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (word_card hb n) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2),
            ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast
        linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)]

/-! ## Numeric choices -/

lemma parameters (hB : 100 ≤ B) (hg : 0 < g) (hh : g ≤ h) :
    ∃ u v : ℕ, 10*u*(h+g/4) < v*(g/4) ∧
      20 * B ≤ u ∧ B + (v + 10 * B + B : ℝ) ≤ 10^8 * B * h/g := by
  obtain ⟨u, v, hs, hu, hv⟩ := exists_parameters hB hg hh
  refine ⟨u, 10*v, ?_, hu, ?_⟩
  · push_cast
    linarith only [hs]
  · push_cast
    rw [show (10:ℝ)^8 = 100 * 10^6 by norm_num, mul_assoc, mul_assoc, mul_div_assoc,
      ← mul_assoc ((10:ℝ)^6)]
    linarith

lemma rate (hg : 10^5 ≤ g) (hh : g ≤ h) :
    2 * h * (g/h/100) + 400 * √(g/h/100) ≤ g / 2 := by
  have hp : 0 < h := by linarith
  have hr : √(g/h/100) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [div_le_one hp |>.mpr hh])
  rw [show 2 * h * (g/h/100) = g/50 by field_simp; ring]
  linarith

lemma height_ok [Fintype X] (hb : (Nat.card X : ℝ) ≤ 2 ^ B)
    {v : ℕ} (hk : 1 ≤ k) (hB : 0 < B)
    (hv : B + (v + 10 * B + B : ℝ) ≤ 10^8 * B * h/g) :
    (Fintype.card (Fin n → X) : ℝ) *
      (((2^(v*n):ℤ):ℝ) * 2^(10*B*n) * 2^(B*n)) ≤
      2^((10^8*B*h/g) * (k*n : ℕ)) := by
  refine (mul_le_mul_of_nonneg_right (word_card hb n) (by positivity)).trans ?_
  have hp : (0:ℝ) < 2 := by norm_num
  rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast (2:ℝ) (v*n),
    ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul, ← add_mul, ← add_mul, ← add_mul]
  exact mul_le_mul hv (by exact_mod_cast Nat.le_mul_of_pos_left n hk)
    (Nat.cast_nonneg _) (le_trans (by positivity) hv)

lemma nonzero_dot [Fintype X] (r : X → ℝ) (c : ℂ) (z : X → ℂ)
    (hn : (r ⬝ᵥ fun i => (c * z i).re) ≠ 0) :
    (fun i => (r i : ℂ)) ⬝ᵥ z ≠ 0 := by
  intro e
  have h : (fun i => (r i : ℂ)) ⬝ᵥ (c • z) = 0 := by rw [dotProduct_smul, e, smul_zero]
  apply hn
  simpa [dotProduct] using congrArg Complex.re h

/-! ## Assembly -/

public theorem assemblyStep [Arith.TransferLaws] [NoisyPrice] : NoisyProbe := by
  constructor
  intro I _ b P z₀ k B g h hk hB _ hb hg hh hP hpaid hU
  let := Fintype.ofFinite I
  have hgp : 0 < g := by linarith
  have hhp : 0 < h := hgp.trans_le hh
  obtain ⟨u, v, hs, hu, hv⟩ := parameters hB hgp hh
  obtain ⟨n, ⟨c, hc⟩, hn⟩ := ((far hU hB hb hg hh hs).and (eventually_gt_atTop 0)).exists
  obtain ⟨hgap, herr⟩ := mesh_numeric hB hb hu hn
  let T := span b n (b.cost+h)
  let V (z) := tpow (P z) n
  obtain ⟨f, r, hr, hnon, agree, ann⟩ :=
    mesh_separate_restricted (span b n (b.cost-g/2)) T (span_mono (by linarith))
      (fun i => (c * V z₀ i).re)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨z, d, hz, hd, he⟩
        exact hc ⟨z, d, hz, hd, fun i => (he i).trans herr⟩)
  have hV (i) : HasForm (fun z => V z i) (k*n) (B*n) :=
    HasForm.prod_fin _ fun j => hP (i j)
  have hT (z) : V z ∈ T := by
    refine Submodule.subset_span ⟨isSymmetric_tpow (P z) _, ?_⟩
    rw [mul_comm]
    exact (hpaid z).tpow _
  obtain ⟨F, hF, ef, er⟩ := pullback T V hV hT f r hr agree
  refine ⟨n, hn, f, F, fun i => (hF i).trans (height_ok hb hk (by linarith) hv), ?_, ?_, ?_⟩
  · intro z
    rw [ef, splitDot_zero]
    rfl
  · rw [er]
    exact nonzero_dot _ _ _ hnon
  intro x y hx hy
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine ann (splitPower n j x y)
    (isIntegral_splitPower hx.integral hy.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    exact norm_splitPower_le_bits (hx.house σ) (hy.house σ) j i
  · intro σ
    rw [show σ ∘ splitPower n j x y = splitPower n j (σ ∘ x) (σ ∘ y) from
      funext (map_splitPower σ _ _ _ _)]
    exact Submodule.subset_span ⟨fun e i => splitPower_perm _ _ _ _ i e,
      tp_splitPower hU.width hgp hh (by positivity) (rate hg hh) (hx.cheap σ) (hy.cheap σ) hj hjn⟩

end NoisyProbe

end OAI.NumberTheory.Transcendence.Tensor.Dual
