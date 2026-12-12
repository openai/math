module

public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
public import OAI.NumberTheory.ABC.Certificate
import OAI.NumberTheory.ABC.Split.DisplacementEncoding
import OAI.NumberTheory.ABC.Split.Pairing
import OAI.NumberTheory.ABC.Witt.JetInverse
import OAI.NumberTheory.ABC.Witt.TranslateBounds

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]

private theorem normalize {Row Col : Type} [Fintype Row] [DecidableEq Col]
    {z : ι → σ → W p s K} {probe : ι → α → Matrix Row Col K}
    {first : α} {target : ι} {wd width degree radius cut : ℝ}
    {G : Matrix Col Row (WP σ s K)} {Φ : WP σ s K}
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hdeg : ∀ c r, Deg (wt p) wd (G c r))
    (hagree : ∀ i a c c', Jet (z i) width
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i a).map (C (σ := σ × Fin s))) c c'))
    (htar : ∀ c c', Jet (z target) width
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      (if c = c' then Φ else 0))
    (hw : radius + cut ≤ width) (hd : wd + radius ≤ degree) :
    OAI.NumberTheory.ABC.HasCert z probe first target degree radius := by
  unfold Low OnSupp at hlow
  push Not at hlow
  obtain ⟨m, hm, hcut⟩ := hlow
  rw [mem_support_iff] at hm
  change coeff m (shift (z target) Φ) ≠ 0 at hm
  rw [← waeval_invDeriv_self] at hm
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hm) radius
  have hw' : radius ≤ width - (Finsupp.weight (wt p)) m :=
    le_sub_iff_add_le.mpr ((add_le_add le_rfl hcut.le).trans hw)
  let H : Matrix Col Row (WP σ s K) := G.map fun g => invDeriv p m g * A
  have product (Y : Matrix Row Col K) (c c' : Col) :
      (H * Y.map (C (σ := σ × Fin s))) c c' =
        invDeriv p m ((G * Y.map (C (σ := σ × Fin s))) c c') * A := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm, mul_comm (G c r), Matrix.map_apply,
      ← smul_eq_C_mul (G c r), map_smul, smul_eq_C_mul, mul_assoc]
    rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · have hd' : wd - (Finsupp.weight (wt p)) m ≤ wd :=
      sub_le_self _ (weight_nonneg (wt_nonneg _) _)
    exact fun c r => ((((hdeg c r).invDeriv m).mono hd').mul ha).mono hd
  · intro i a c c'
    rw [product, product]
    exact (((hagree i a c c').invDeriv m).mono hw').mul_right _
  · intro c c'
    rw [product]
    refine ((((htar c c').invDeriv m).mono hw').mul_right _).trans ?_
    rw [Matrix.one_apply]
    split
    · exact hinv
    · rw [map_zero, zero_mul]

private theorem pairing {Alt τ : Type} {J : ℕ} {d cut radius : ℝ}
    [Finite σ] [DecidableEq σ] [Fintype τ]
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    {Φ : WP σ s K}
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      coeff m.val (R i ℓ t * ordShift (x i) (monomial I.val 1)))
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (C Φ))
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hw : radius + cut ≤ d) (hd : D + radius ≤ bound) :
    OAI.NumberTheory.ABC.HasCert z probe first target bound radius := by
  let V (m : Mon σ J) : Mixed σ s K :=
    ordinary (translate (-x target) (monomial m.val 1))
  have hl (m : Mon σ J) : (V m).totalDegree ≤ J :=
    (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => coeff r.2.val (B r.1 * V m)
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        (coeff k.val (C Φ * ordShift (x i) (V m))) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine normalize (G := G) hlow ?_ ?_ ?_ hw hd
  · exact fun m r => (((hW r.1).mul (.ordinary _)) r.2.val).mono (add_zero D).le
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    unfold V
    rw [← ordinary_translate, translate_translate, add_neg_cancel, translate_zero,
      AlgHom.id_apply, ordinary_monomial, map_one, C_mul_monomial, mul_one,
      coeff_monomial_apply]
    apply Jet.of_eq
    simp only [Mon.val_injective.eq_iff]

variable [NeZero s]

private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) (coeff m (translate u (h * monomial I 1)))) =
      coeff m (ordShift x (ordinary h') * ordShift x (monomial I 1)) := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

private theorem move_base (q : MvPolynomial σ ℤ) (T : ℕ) :
    (aeval (basePow p s) (map (algebraMap ℤ (ZMod p)) q)) ^ T =
      aeval (fun i => (X (i, 0) : WP σ s (ZMod p))) q ^ (T * p ^ (s - 1)) := by
  rw [mul_comm T, pow_mul, ← iterateFrobenius_def, map_aeval, aeval_map_algebraMap,
    aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (WP σ s (ZMod p)) from Subsingleton.elim ..]
  rfl

variable [Fintype σ] {T : ℕ} {u E : ℝ}

/-- One prescribed polynomial at our parameters. -/
private theorem encoded {b : ℝ} {j : ℕ} {R : WP σ s (ZMod p)}
    (q : MvPolynomial σ ℤ)
    (hM : Deg (wt p) (b * (T * P p s)) R)
    (hE : Deg (energy p) (E * (T * P p s)) R)
    (hf : Fintype.card σ ≤ T) (hj : 2*j ≤ T) :
    DisplacementEncoded p (2*j) (map (algebraMap ℤ (ZMod p)) (q ^ (T - 2*j)))
      ((E + 2) * (T * P p s)) ⌈b * T + 2*j*q.totalDegree⌉₊
      (C (aeval (fun i => X (i, 0)) q ^ (T * p ^ (s - 1)) * R)) := by
  let n := q.totalDegree
  have hd : (map (algebraMap ℤ (ZMod p)) q).totalDegree ≤ n :=
    Finset.sup_mono (support_map_subset ..)
  have hw : E * (T * P p s) + Fintype.card σ * P p s + P p s * ↑(2*j) ≤
      (E + 2) * (T * P p s) := by
    have := @P_nonneg p s
    linear_combination
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hf) +
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hj)
  have h := displacementEncoded_prod (b := fun _ : Unit => T) (n := fun _ => n)
    (M := b*T + T*n) (fun _ => hd)
    (by rw [Fintype.sum_unique, add_sub_cancel_right, mul_assoc]; exact hM) hE hw
  have he : b*T + T*n - ↑((T - 2*j) * n) = b*T + 2*j*n := by
    rw [Nat.cast_mul, Nat.cast_sub hj]; push_cast; ring
  rw [map_pow]
  simpa only [Fintype.prod_unique, Fintype.sum_unique, he, move_base] using h

public theorem Plan.certificate [Fintype α] [DecidableEq α] [DecidableEq σ]
    (g : Plan σ α) {z : ι → σ → ℤ} {first : α} {target : ι}
    {degree radius : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/100) (hf : Fintype.card σ ≤ T)
    (hd : (E + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ u * (T * (p : ℝ) ^ (s - 1))) :
    let D := T * p ^ (s - 1)
    let zw (i : ι) (t : σ) : W p s (ZMod p) := z i t
    ∀ Ψ : WP σ s (ZMod p),
    ¬ Low (wt p) (u * D) (shift (zw target) Ψ) →
    (∀ a, ∃ R : WP σ s (ZMod p),
      Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
      ∀ i, Jet (zw i) (2 * u * D)
        (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ) →
    OAI.NumberTheory.ABC.HasCert zw (fun i a => (g.S T (J u T) (z i) a).map Int.cast)
      first target degree radius := by
  intro D zw Ψ hlow reps
  have e : (D : ℝ) = T * P p s := by rw [P, ← Nat.cast_pow, ← Nat.cast_mul]
  have hp : 0 < P p s := P_pos
  let j := J u T
  have hdj : 2 * u * D < P p s * (j + 1) := by
    rw [e, ← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hj : 2*j ≤ T :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans (three_J_le_nat hu hu' T)
  let x (i : ι) := center (zw i)
  let H (a : α) : Mixed σ s (ZMod p) :=
    ordinary (map (algebraMap ℤ (ZMod p)) (g.q a ^ (T - 2*j)))
  have factors (a : α) : ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((E + 2) * D) B ∧
      B.totalDegree + j ≤ g.L T j a ∧
      ∀ i, Rect (zw i) (2 * u * D) j (ordShift (x i) (H a * B)) (C Ψ) := by
    obtain ⟨R, hM, hE, hz⟩ := reps a
    rw [e] at hM hE
    obtain ⟨B, hW, ht, hrect⟩ := encoded (g.q a) hM hE hf hj
    rw [← e] at hW
    refine ⟨B, hW, Nat.add_le_add ht le_rfl, fun i => ?_⟩
    refine (hrect.rect hdj (zw i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hz i)
  have hr' : radius ≤ u * D := by rw [e]; exact hr
  choose B hw ht hrect using factors
  refine pairing (d := 2 * u * D) x
    (fun i a t => if t = a then ordShift (x i) (H a) else 0)
    B ?_ hw ht ?_ hlow ?_ ?_
  · intro i a t I m
    rw [Matrix.map_apply, S, Matrix.of_apply]
    by_cases h : t = a
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (g.q a ^ (T - 2*j)) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i a
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect a i
  · linear_combination hr'
  · have := hu'.trans (by norm_num : (1 : ℝ)/100 ≤ 1)
    refine le_trans ?_ hd
    change _ ≤ (E + 3) * (T * P p s)
    rw [← e]
    linear_combination hr' + (D : ℝ) * this

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
