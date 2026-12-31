module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Interpolation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SmallAlias

/-!
# Sparse exact alias with bounded arithmetic cost
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Filter
open scoped Topology ComplexConjugate

lemma recur (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : ℕ, ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
      ∃ t : ℕ, Even t ∧ 2 ≤ t ∧ t ≤ T ∧ ∀ i, ‖z i ^ t - 1‖ < δ := by
  obtain ⟨S, _, sf, cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : Fin n → ℂ) 1).totallyBounded (δ / 2) (by positivity)
  let := sf.fintype
  let N := Fintype.card S
  refine ⟨2 * N, fun z hz ↦ ?_⟩
  let x (i : Fin (N + 1)) := z ^ (2 * i.val)
  have in_b (i) : ∃ s : S, dist (x i) s.val < δ / 2 := by
    have : x i ∈ Metric.closedBall 0 1 :=
      Metric.mem_closedBall.mpr (by simp [x, pi_norm_le_iff_of_nonneg, hz])
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (cover this)
    obtain ⟨hs, e⟩ := Set.mem_iUnion.mp hs
    exact ⟨⟨s, hs⟩, e⟩
  choose f hf using in_b
  obtain ⟨i, j, ij, e⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i, j, n, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
    rcases n.lt_or_gt with h | h
    · exact ⟨_, _, h, e⟩
    · exact ⟨_, _, h, e.symm⟩
  have d : dist (x j) (x i) < δ := calc
    _ ≤ _ := dist_triangle_right _ _ (f j).val
    _ < _ := by have := hf i; rw [e] at this; linarith [hf j]
  let t := 2 * (j.val - i.val)
  refine ⟨t, even_two_mul _, by unfold t; omega, by unfold t; omega, fun k ↦ ?_⟩
  have he : x j k - x i k = (z k ^ t - 1) * z k ^ (2 * i.val) := by
    simp only [x, Pi.pow_apply, sub_mul, one_mul, ← pow_add]
    rw [show t + 2 * i.val = 2 * j.val by unfold t; omega]
  simpa [dist_eq_norm, he, hz] using (dist_le_pi_dist _ _ k).trans_lt d

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Model

variable (m : Model ℓ)

-- Take even powers for near-identity, then use sparse interpolation.
lemma rough :
    ∃ L : ℕ, ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ p : Nat.Primes,
    ∃ (t : Fin (L + 1) → ℕ) (c : Fin (L + 1) → ℂ),
      (∀ i, Even (t i)) ∧
      (∀ i, 2 ≤ t i ∧ t i ≤ T) ∧
      (∀ i, ‖c i - if i = 0 then 1 else 0‖ ≤ ε) ∧
      ∀ z ∈ m.L p, ∑ i, c i * m.σ z ^ t i = 1 := by
  obtain ⟨L, h⟩ := small_alias m.n
  refine ⟨L, fun ε he ↦ ?_⟩
  obtain ⟨k, hk, δ, hd, ali⟩ := h ε he
  obtain ⟨T, hT⟩ := recur m.n hd
  obtain ⟨K, hK⟩ := (Set.finite_range k).bddAbove
  refine ⟨T * (K + 1), fun p ↦ ?_⟩
  let u (i : Fin m.n) := if h : i.val < m.r p then m.σ (m.ν p ⟨_, h⟩) else 1
  have norm (i) : ‖u i‖ = 1 := by
    unfold u
    split
    · exact m.unit (m.ν_mem p _)
    · simp
  obtain ⟨t, ev, two, top, hu⟩ := hT u norm
  obtain ⟨c, s, e⟩ := ali _ hu
  refine ⟨Fin.cons t (fun i ↦ t * k i), Fin.cons 1 c, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa
    | succ j => simpa using ev.mul_right (k j)
  · intro i
    cases i using Fin.cases with
    | zero => simpa using And.intro two (top.trans (Nat.le_mul_of_pos_right T (Nat.succ_pos K)))
    | succ j =>
      have le : k j ≤ K := hK ⟨j, rfl⟩
      rw [Fin.cons_succ]
      exact ⟨two.trans (Nat.le_mul_of_pos_right _ (hk j)),
        Nat.mul_le_mul top (le.trans (Nat.le_succ K))⟩
  · intro i
    cases i using Fin.cases <;> simp [he.le, s]
  · intro z hz
    obtain ⟨j, rfl⟩ := (m.range_ν p).mpr hz
    have ee := e (Fin.castLE (m.r_le p) j)
    simp [u] at ee
    simp [Fin.sum_univ_succ, pow_mul, ← ee]

-- Gaussian rational approximation, integrally at ℓ.
lemma grid {δ : ℝ} (hd : 0 < δ) (hle : δ ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ ℓ.Coprime q ∧ ∀ z : ℂ, ‖z‖ ≤ 2 →
      ∃ a : m.E, Small q 3 a ∧ ‖z - m.α a‖ ≤ δ := by
  obtain ⟨i, hi⟩ := m.i
  have sq : i ^ 2 = -1 := m.α.injective (by simp [hi])
  have int : IsIntegral ℤ i := .of_pow (by decide : 0 < 2) (sq.symm ▸ isIntegral_one.neg)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  let q := ℓ * n + 1
  have le : n ≤ q := by
    exact (Nat.le_mul_of_pos_left _ (Fact.out : ℓ.Prime).pos).trans (Nat.le_succ _)
  have two : 2 < (q : ℝ) * δ := (div_lt_iff₀ hd).mp (hn.trans_le (by exact_mod_cast le))
  have qp : 0 < q := Nat.succ_pos _
  refine ⟨q, qp, by simp [q], fun z hz ↦ ?_⟩
  let x := (q : ℂ) * z
  let a : m.E := (⌊x.re⌋ + ⌊x.im⌋ * i) / q
  have eq : (q : m.E) * a = (⌊x.re⌋ : m.E) + ⌊x.im⌋ * i := by
    dsimp [a]
    have : (q : m.E) ≠ 0 := by exact_mod_cast qp.ne'
    field_simp
  have near : ‖z - m.α a‖ ≤ δ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (q : ℝ))
    rw [← Complex.norm_natCast q, ← norm_mul, mul_sub,
      ← show m.α ((q : m.E) * a) = (q : ℂ) * m.α a from by simp, eq]
    rw [Complex.norm_natCast]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_trans ?_ two.le)
    have bd (y : ℝ) : |y - ⌊y⌋| ≤ 1 :=
      abs_le.mpr (by constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y])
    change |(x - _).re| + |(x - _).im| ≤ _
    simpa [hi] using (add_le_add (bd x.re) (bd x.im)).trans_eq (by norm_num : (1 : ℝ) + 1 = 2)
  have h3 : ‖m.α a‖ ≤ 3 := by linarith [norm_sub_norm_le (m.α a) z, norm_sub_rev z (m.α a)]
  refine ⟨a, ⟨?_, fun σ ↦ ?_⟩, near⟩
  · rw [eq]
    exact (isIntegral_intCast _).add ((isIntegral_intCast _).mul int)
  · have : σ i ^ 2 = Complex.I ^ 2 := by rw [← map_pow, sq]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
    · simpa [a, hi, h] using h3
    · have : σ a = conj (m.α a) := by simp [a, h, hi]
      simpa [this]

variable {I : Type} [Fintype I]

-- Having an exact complex expression, approximate the coefficients
-- and repair with consecutive powers. Here we use interpolation both to
-- bound heights and, by uniqueness, for stability (interpolate residual
-- errors).
lemma repair (p : Nat.Primes) {T q : ℕ} {δ : ℝ} (hd : 0 < δ)
    (t : I → ℕ) (ht : ∀ i, t i ≤ T)
    (c : I → ℂ) (hc : ∀ z ∈ m.L p, ∑ i, c i * m.σ z ^ t i = 1)
    (a : I → A) (ha : ∀ i, Small q 3 (a i)) (err : ∀ i, ‖c i - m.σ (a i)‖ ≤ δ) :
    let H := (2 : ℝ) ^ (m.n * (T + 2))
    let d := p.val ^ (m.w * (m.n * (T + 2)))
    ∃ b : m.T p → A,
      (∀ j, Small (q * d) (H + Fintype.card I * (3 * H)) (b j)) ∧
      (∀ j, ‖m.σ (b j)‖ ≤ Fintype.card I * (δ * H)) ∧
      ∀ z ∈ m.L p, (∑ i, a i * z ^ t i) +
        ∑ j, b j * z ^ (j.val + 2) = 1 := by
  intro H d
  have interp (s : ℕ) (hs : s ≤ T) : ∃ v : m.T p → A, (∀ j, Small d H (v j)) ∧
      ∀ z ∈ m.L p, ∑ j, v j * z ^ (j.val + 2) = z ^ s := by
    obtain ⟨v, hv, e⟩ := m.interp p .high (s - 2) (T + 2) (by omega)
    refine ⟨v, hv, fun z hz ↦ ?_⟩
    simp only [sign, zpow_one] at e
    simp only [pow_add, ← mul_assoc, ← Finset.sum_mul, e z hz]
    rw [zpow_sub₀ (m.nz hz)]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (m.nz hz))
  obtain ⟨w, hw, w0⟩ := interp 0 (Nat.zero_le _)
  choose v hv v0 using fun i ↦ interp (t i) (ht i)
  simp only [pow_zero] at w0
  let b (j) := w j - ∑ i, a i * v i j
  have e : (fun j ↦ m.σ (w j)) = (fun j ↦ ∑ i, c i * m.σ (v i j)) := by
    apply vdm (m.σ.injective.comp (m.ν_injective p))
    intro k
    let z := m.ν p k
    have hz : z ∈ m.L p := m.ν_mem p k
    simp only [Function.comp_apply]
    have nz : m.σ z ≠ 0 := by simp [m.nz hz]
    apply mul_right_cancel₀ (pow_ne_zero 2 nz)
    change (∑ j, m.σ (w j) * m.σ z ^ j.val) * _ =
      (∑ j, (∑ i, c i * m.σ (v i j)) * m.σ z ^ j.val) * _
    have v1 (i) : ∑ j, m.σ (v i j) * m.σ z ^ (j.val + 2) = m.σ z ^ t i := by
      simpa using congrArg m.σ (v0 i z hz)
    simp only [Finset.sum_mul, mul_assoc, ← pow_add]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, v1, hc z hz]
    simpa using congrArg m.σ (w0 z hz)
  refine ⟨b, fun j ↦ ?_, fun j ↦ ?_, fun z hz ↦ ?_⟩
  · exact ((hw j).mono (dvd_mul_left d q) le_rfl).sub (by
      simpa using Small.sum (s := Finset.univ) (fun i _ ↦ (ha i).mul (hv i j)))
  · have err_eq : m.σ (b j) = ∑ i, (c i - m.σ (a i)) * m.σ (v i j) := by
      unfold b
      rw [map_sub, map_sum, congr_fun e j]
      simp [map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [err_eq]
    exact (norm_sum_le ..).trans (by
      have h (i) : ‖(c i - m.σ (a i)) * m.σ (v i j)‖ ≤ δ * H := by
        rw [norm_mul]
        exact mul_le_mul (err _) ((hv _ _).arch _) (norm_nonneg _) hd.le
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i))
  · simp only [b, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, w0 z hz, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, v0 _ z hz]
    ring

-- Descent for that correction.
lemma repair_rents (p : Nat.Primes) (t : I → ℕ) (a : I → A) (b : m.T p → A)
    (ha : ∀ i, m.Rent p (t i) (a i))
    (e : ∀ z ∈ m.L p, (∑ i, a i * z ^ t i) + ∑ j, b j * z ^ (j.val + 2) = 1)
    (k : m.T p) : m.Rent p ((k.val + 2 : ℕ) : ℤ) (b k) := by
  have e2 (n : ℕ) : sign .high * (2 + n) = ((n + 2 : ℕ) : ℤ) := by simp [sign, add_comm]
  rw [← e2]
  let f (x : A) := 1 - ∑ i, m.E.emb (m.lease p (t i) (a i)) * x ^ (t i : ℤ)
  refine m.rents p .high 2 b f (by intro g hg z; simp [f, hg]) ?_ k
  intro z hz
  unfold f
  simp only [(ha _).raw_mul]
  simp only [e2, zpow_natCast]
  exact eq_sub_of_add_eq' (e z hz)

lemma embed_angle {x : m.E} {d : ℕ} {h : ℝ} (s : Small d h x) :
    Small d h (m.E.emb x) :=
  ⟨by
    have v : IsIntegral ℤ (m.E.emb _) := s.integral.map m.E.emb.toIntAlgHom
    simpa using v, fun σ ↦ s.arch (σ.comp m.E.emb)⟩

/-- Alias in normalized powers. Length independent even of ε. -/
public theorem echo :
    ∃ L, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (q R T : ℕ) (C : ℝ), 0 < q ∧ ℓ.Coprime q ∧
      ∀ p : Nat.Primes, ∃ (t : Fin (L + 1) → ℕ) (a : Fin (L + 1) → A),
        (∀ i, 2 ≤ t i ∧ t i ≤ T ∧ Small (q * p.val ^ R) C (a i) ∧
          m.Rent p (t i) (a i) ∧
          ‖m.σ (a i) - if i.val = 0 then 1 else 0‖ ≤ ε) ∧
        ∀ z ∈ m.L p, ∑ i, a i * z ^ t i = 1 := by
  obtain ⟨L, h⟩ := m.rough
  refine ⟨L + m.n, fun ε he he' ↦ ?_⟩
  obtain ⟨T, g⟩ := h (ε / 2) (by positivity)
  let H := (2 : ℝ) ^ (m.n * (T + 2))
  let R := m.w * (m.n * (T + 2))
  let I := Fin (L + 1)
  let N := (Fintype.card I : ℝ)
  have hH : 0 < H := by unfold H; positivity
  have hN : 0 < N := by unfold N I; positivity
  let δ := min (ε / 2) (ε / (N * H))
  have hd : 0 < δ := by unfold δ; positivity
  have de : δ ≤ ε / 2 := min_le_left ..
  obtain ⟨q, qp, qc, net⟩ := m.grid hd (by linarith)
  refine ⟨q, R, T + m.n + 2, max 3 (H + N * (3 * H)), qp, qc, fun p ↦ ?_⟩
  obtain ⟨t, c, ev, ht, small, hc⟩ := g p
  have cn (i) : ‖c i‖ ≤ 2 := by
    specialize small i
    split at small
    · have := norm_sub_norm_le (c i) 1
      rw [norm_one] at this
      linarith
    · rw [sub_zero] at small
      linarith
  choose a₀ ha₀ err using fun i ↦ net _ (cn i)
  let a i := m.E.emb (a₀ i)
  have ha (i) : Small q 3 (a i) := embed_angle m (ha₀ i)
  have ra (i) : m.Rent p (t i) (a i) := m.rent_even p _ (ev i) _
  obtain ⟨b, hb, eb, eq⟩ := m.repair p hd t (fun i ↦ (ht i).2) c hc a ha err
  obtain ⟨pad, hpad⟩ := Nat.exists_eq_add_of_le (m.r_le p)
  rw [show L + m.n + 1 = (L + 1) + (m.r p + pad) by omega]
  refine ⟨Fin.append t (Fin.append (fun j ↦ j.val + 2) (fun _ ↦ 2)),
    Fin.append a (Fin.append b (fun _ ↦ 0)), fun i ↦ ?_, ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.append_left]
      refine ⟨(ht i).1, (ht i).2.trans (by omega), (ha i).mono (dvd_mul_right ..)
        (le_max_left ..), ra i, ?_⟩
      have iff0 : (Fin.castAdd (m.r p + pad) i).val = 0 ↔ i = 0 := by
        rw [Fin.val_castAdd, Fin.ext_iff, Fin.val_zero]
      rw [if_congr iff0 rfl rfl]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (c i) _).trans ((add_le_add
        (show ‖m.σ (a i) - c i‖ ≤ ε / 2 by rw [norm_sub_rev]; exact (err i).trans de)
          (small i)).trans
          (by linarith : ε / 2 + ε / 2 ≤ ε))
    | right j =>
      rw [Fin.append_right, Fin.append_right, Fin.val_natAdd, ite_eq_right (by omega), sub_zero]
      induction j using Fin.addCases with
      | left k =>
        rw [Fin.append_left, Fin.append_left]
        refine ⟨by omega, by omega, (hb k).mono dvd_rfl (le_max_right ..),
          m.repair_rents p _ _ _ ra eq k, (eb k).trans ?_⟩
        change N * (δ * H) ≤ ε
        rw [mul_left_comm]
        exact (le_div_iff₀ (by positivity)).mp (min_le_right ..)
      | right k =>
        rw [Fin.append_right, Fin.append_right, map_zero, norm_zero]
        exact ⟨le_rfl, by omega, Small.zero (by positivity),
          m.rent p _ _ ⟨0, by simp⟩, he.le⟩
  · intro z hz
    simpa [Fin.sum_univ_add] using eq z hz

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
