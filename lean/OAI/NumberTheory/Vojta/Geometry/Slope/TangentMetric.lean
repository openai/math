module

public import OAI.NumberTheory.Vojta.Geometry.Slope.JacobianEnvelope
public import OAI.NumberTheory.Vojta.Geometry.Slope.Admissibility
public import OAI.NumberTheory.Vojta.Geometry.Foliation.Algebraicity
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
# The tangent metric

Here we build the tangent metric, assuming the determinant bound. It tests
dlogs of units, or all dlogs if the step is zero. A priori, supremal
seminorms over an infinite family might not even be finite; determinant
control is used to get adelicity. We also check closure of unit balls
under Lie bracket.
-/

@[expose] public section
noncomputable section

open MeasureTheory Module KaehlerDifferential

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V k K ι : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

/-- The canonical pairing. -/
def pair : Derivation k K K ≃ₗ[K] Dual K Ω[K⁄k] :=
  (linearMapEquivDerivation k K).symm

lemma pair_D (d : Derivation k K K) (x : K) :
    pair d (D k K x) = d x :=
  d.liftKaehlerDifferential_comp_D x

lemma pair_dlog (d : Derivation k K K) (x : K) :
    pair d (dlog k x) = d x / x := by
  rw [dlog, map_smul, smul_eq_mul, pair_D, div_eq_inv_mul]

variable (k K) in
lemma finite_differentials [FiniteDimensional K (Derivation k K K)] :
    FiniteDimensional K Ω[K⁄k] :=
  (finite_dual_iff K).mp (pair (k := k) (K := K)).finiteDimensional

variable (k K) in
lemma differential_basis [CharZero K] [FiniteDimensional K (Derivation k K K)] :
    ∃ (I : Type) (_ : Fintype I) (t : I → K), AlgebraicIndependent k t ∧
      ∃ b : Basis I K Ω[K⁄k], ∀ i, b i = D k K (t i) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  let b := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis hs
  have := finite_differentials k K
  have := b.linearIndependent.finite
  exact ⟨s, Fintype.ofFinite _, _, hs.1, b, OAI.NumberTheory.Transcendence.Fields.kaehlerBasis_apply hs⟩

/-! ## Denominator estimates -/

lemma lat_smul_mem {a : K} (ha : G.abs v a ≤ 1) {ω} (hω : ω ∈ G.lat k τ v) :
    a • ω ∈ G.lat k τ v :=
  (G.lat k τ v).smul_mem (⟨a, ha⟩ : G.localO v) hω

lemma lat_mem_D {x : K} (hx : G.abs v x ≤ 1) :
    D k K x ∈ G.lat k τ v := by
  have unit (y : K) (hy : G.abs v y = 1) : D k K y ∈ G.lat k τ v := by
    rw [← self_smul_dlog]
    exact lat_smul_mem hy.le (lat_mem (.inr hy))
  rcases hx.eq_or_lt with h|h
  · exact unit x h
  · have h1 : G.abs v (1 + x) = 1 := by
      rw [(G.nonarch v).add_eq_left_of_lt (map_neg_eq_map _) (by rwa [map_one]), map_one]
    simpa using unit (1+x) h1

lemma log_majorant (G : GloballyValuedField K V) [Fintype ι] (x : ι → K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v, 0 ≤ g v ∧ ∀ i, G.abs v (x i) ≤ Real.exp (g v) := by
  refine ⟨fun v => ∑ i, |Real.log (G.abs v (x i))|,
    integrable_finsetSum _ (fun _ _ => (G.integrable _).abs), fun v =>
    ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun i => ?_⟩⟩
  exact Real.le_exp_of_log_le ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (Real.log (G.abs v (x j)))) (Finset.mem_univ i)))

/-- After columnwise scaling of adelically bounded cost, basis
differentials belong to the lattice everywhere. -/
lemma scale_basis (G : GloballyValuedField K V) (τ : V → ℝ) [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) {t : ι → K}
    (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ v i, ∃ a : K, Real.exp (-g v) ≤ G.abs v a ∧
        G.abs v a ≤ 1 ∧ a • b i ∈ G.lat k τ v := by
  obtain ⟨r, hr, hm⟩ := G.log_majorant t
  refine ⟨fun v => r v + r v, hr.add hr, fun v i => ?_⟩
  dsimp only
  rcases le_or_gt (G.abs v (t i)) 1 with h | h
  · refine ⟨1, ?_, (map_one _).le, ?_⟩
    · rw [map_one, Real.exp_le_one_iff, neg_nonpos]
      exact add_nonneg (hm v).1 (hm v).1
    rw [one_smul, hb]
    exact lat_mem_D h
  · have hi := inv_le_one_of_one_le₀ h.le
    refine ⟨-((t i)⁻¹ ^ 2), ?_, ?_, ?_⟩
    · rw [Real.exp_neg, Real.exp_add, AbsoluteValue.map_neg, map_pow, map_inv₀, inv_pow, sq]
      have hp := zero_lt_one.trans h
      exact inv_anti₀ (mul_pos hp hp) (mul_self_le_mul_self hp.le ((hm v).2 i))
    · rw [AbsoluteValue.map_neg, map_pow, map_inv₀]
      exact pow_le_one₀ (by positivity) hi
    · rw [hb, ← Derivation.leibniz_inv]
      exact lat_mem_D (by rwa [map_inv₀])

lemma DetBound.lat_coord [Fintype ι] (h : G.DetBound k τ)
    {t : ι → K} (ht : AlgebraicIndependent k t)
    (b : Basis ι K Ω[K⁄k]) (hb : ∀ i, b i = D k K (t i)) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, ∀ i, G.abs v (b.repr ω i) ≤ Real.exp (g v) := by
  classical
  obtain ⟨f, hf, -, hdet⟩ := h ht b LinearMap.id Function.injective_id hb
  obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
  refine ⟨fun v => f v - Fintype.card ι * (-r v), hf.sub (hr.neg.const_mul _), ?_⟩
  filter_upwards [hdet] with v hv ω hω i
  choose a hlo hup ha using hs v
  have hh := hv (fun j => a j • Function.update (⇑b) i ω j) (fun j => by
    rw [Function.update_apply]
    split
    · exact lat_smul_mem (hup j) hω
    · exact ha j)
  rw [b.det.map_smul_univ, OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul,
    map_prod] at hh
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), Real.exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ((G.abs v).nonneg _)) hh
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun j _ => hlo j)

lemma pair_bound [Fintype ι]
    (b : Basis ι K Ω[K⁄k]) (d : Derivation k K K) (ω : Ω[K⁄k])
    {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hd : ∀ i, G.abs v (pair d (b i)) ≤ Y)
    (hw : ∀ i, G.abs v (b.repr ω i) ≤ X) :
    G.abs v (pair d ω) ≤ X * Y := by
  rw [← b.sum_repr ω, map_sum]
  refine abs_sum_le_max (mul_nonneg hX hY) fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hw i) (hd i) ((G.abs v).nonneg _) hX

lemma DetBound.lat_eval [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (d : Derivation k K K) :
    ∃ g : V → ℝ, Integrable g G.μ ∧
      ∀ᵐ v ∂G.μ, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ Real.exp (g v) := by
  obtain ⟨_, _, _, ht, b, hb⟩ := differential_basis k K
  obtain ⟨f, hf, hw⟩ := h.lat_coord ht b hb
  obtain ⟨r, hr, hd⟩ := G.log_majorant (fun i => pair d (b i))
  refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
  filter_upwards [hw] with v hv ω hω
  rw [Real.exp_add]
  exact pair_bound b d ω (Real.exp_nonneg _) (Real.exp_nonneg _) (hd v).2 (hv _ hω)

/-! ## Polar seminorm -/

/-- `p` tests exactly against our differential lattice. -/
def IsPolar (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) (p : UltrametricSeminorm (G.abs v) (Derivation k K K)) : Prop :=
  ∀ d c, p d ≤ c ↔ ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c

lemma exists_polar
    (h : ∀ d : Derivation k K K, ∃ c, ∀ ω ∈ G.lat k τ v, G.abs v (pair d ω) ≤ c) :
    ∃ p : UltrametricSeminorm (G.abs v) (Derivation k K K), G.IsPolar τ v p := by
  let q (d : Derivation k K K) (ω : G.lat k τ v) := G.abs v (pair d ω)
  have hb d : BddAbove (Set.range (q d)) := by
    obtain ⟨c, hc⟩ := h d
    exact ⟨c, Set.forall_mem_range.mpr fun ω => hc _ ω.property⟩
  refine ⟨⟨fun d => iSup (q d), ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ => Real.iSup_nonneg fun _ => (G.abs v).nonneg _
  · intro d e
    refine ciSup_le fun ω => ?_
    unfold q
    rw [map_add, LinearMap.add_apply]
    exact (G.nonarch v _ _).trans (max_le_max (le_ciSup (hb d) ω) (le_ciSup (hb e) ω))
  · intro a d
    rw [Real.mul_iSup_of_nonneg ((G.abs v).nonneg _)]
    refine iSup_congr fun ω => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  · exact fun d c => (ciSup_le_iff (hb d)).trans Subtype.forall

lemma DetBound.exists_polar [CharZero K] [Countable K] [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) :
    ∃ m : AdelicMetric G (Derivation k K K), ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v) := by
  have : Countable (Derivation k K K) := (finBasis K _).equivFun.injective.countable
  have : ∀ v, Nonempty (UltrametricSeminorm (G.abs v) (Derivation k K K)) := fun v =>
    ⟨⟨fun _ => 0, fun _ => le_rfl, fun _ _ => le_max_left _ _, fun _ _ => (mul_zero _).symm⟩⟩
  choose! m hm using fun v => GloballyValuedField.exists_polar (G := G) (τ := τ) (v := v) (k := k)
  choose r _ hr using h.lat_eval
  refine ⟨m, ?_⟩
  filter_upwards [ae_all_iff.mpr hr] with v hv
  exact hm v fun d => ⟨_, hv d⟩

variable {p : UltrametricSeminorm (G.abs v) (Derivation k K K)}

lemma IsPolar.test (hp : G.IsPolar τ v p) (d : Derivation k K K) (c : ℝ) :
    p d ≤ c ↔ ∀ x : K, (τ v = 0 ∨ G.abs v x = 1) → G.abs v (d x / x) ≤ c := by
  rw [hp d c]
  constructor
  · intro h x hx
    rw [← pair_dlog]
    exact h _ (lat_mem hx)
  · intro h ω hω
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨x, hx, rfl⟩ := hω
      rw [pair_dlog]; exact h x hx
    | zero => simpa using h 1 (.inr (map_one _))
    | add ω η _ _ h₁ h₂ =>
      rw [map_add]
      exact (G.nonarch v _ _).trans (max_le h₁ h₂)
    | smul a ω _ h₁ =>
      change G.abs v (pair d ((a : K) • ω)) ≤ c
      rw [map_smul, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left ((G.abs v).nonneg _) a.property).trans h₁

variable {m : AdelicMetric G (Derivation k K K)}

lemma measurable_polar [Countable K] (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v))
    (hτ : AEMeasurable τ G.μ) (d : Derivation k K K) :
    AEMeasurable (fun v => m v d) G.μ := by
  let s (x : K) := {v | τ v = 0 ∨ G.abs v x = 1}
  have hs (x : K) : NullMeasurableSet (s x) G.μ :=
    (nullMeasurableSet_eq_fun hτ (aemeasurable_const (b := 0))).union
      (nullMeasurableSet_eq_fun (G.aemeasurable x) (aemeasurable_const (b := 1)))
  let f x := (s x).indicator (fun v => G.abs v (d x / x))
  have hf x : AEMeasurable (f x) G.μ := (G.aemeasurable _).indicator₀ (hs x)
  refine (AEMeasurable.iSup hf).congr ?_
  filter_upwards [hm] with v hp
  have h x : f x v ≤ m v d := by
    unfold f
    by_cases hv : v ∈ s x
    · rw [Set.indicator_of_mem hv]
      exact (hp.test d _).mp le_rfl x hv
    · rw [Set.indicator_of_notMem hv]
      exact (m v).nonneg _
  refine le_antisymm (ciSup_le h) ((hp.test d _).mpr fun x hx => ?_)
  have hx' : f x v = G.abs v (d x / x) := Set.indicator_of_mem (show v ∈ s x from hx) _
  rw [← hx']
  exact le_ciSup (f := fun y => f y v) ⟨_, Set.forall_mem_range.mpr h⟩ x

lemma DetBound.good_polar [CharZero K] [Countable K]
    [FiniteDimensional K (Derivation k K K)]
    (h : G.DetBound k τ) (hτ : AEMeasurable τ G.μ)
    (hm : ∀ᵐ v ∂G.μ, G.IsPolar τ v (m v)) :
    m.Good where
  measurable := measurable_polar hm hτ
  bounded d := by
    obtain ⟨g, hg, hw⟩ := h.lat_eval d
    refine ⟨g, hg, ?_⟩
    filter_upwards [hm, hw] with v hp hv using (hp d _).mpr hv
  lower l := by
    have := finite_differentials k K
    obtain ⟨ω, rfl⟩ := ((evalEquiv K Ω[K⁄k]).trans pair.dualMap).surjective l
    obtain ⟨_, _, _, _, b, hb⟩ := differential_basis k K
    obtain ⟨r, hr, hs⟩ := G.scale_basis τ b hb
    obtain ⟨f, hf, hw⟩ := G.log_majorant (b.repr ω)
    refine ⟨fun v => f v + r v, hf.add hr, ?_⟩
    filter_upwards [hm] with v hp d
    rw [Real.exp_add, mul_assoc]
    refine pair_bound b d ω (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((m v).nonneg _))
      (fun i => ?_) (hw v).2
    obtain ⟨a, ha, -, hx⟩ := hs v i
    have hy := (hp d _).mp le_rfl _ hx
    rw [map_smul, smul_eq_mul, map_mul] at hy
    rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right ha ((G.abs v).nonneg _)).trans hy

/-! ## Regularity -/

lemma IsPolar.strict (hp : G.IsPolar τ v p) (hnd : p.Nondegenerate) : p.Strict := by
  intro d hd c hc
  have pos := hnd.pos hd
  have near {s : ℝ} (hs : s < p d) : ∃ a, s < G.abs v a ∧ G.abs v a ≤ p d := by
    have hn := mt (hp d s).mpr hs.not_ge
    push Not at hn
    obtain ⟨ω, hω, ha⟩ := hn
    exact ⟨_, ha, (hp d _).mp le_rfl ω hω⟩
  obtain ⟨a, h₁, h₂⟩ := near (div_lt_self pos hc)
  rcases h₂.eq_or_lt with h|h
  · exact ⟨a, h.ge, h.trans_lt (lt_mul_of_one_lt_left pos hc)⟩
  obtain ⟨b, h₃, h₄⟩ := near h
  have hc' := zero_lt_one.trans hc
  have ha := (div_pos pos hc').trans h₁
  let r := b / a
  have hr : 1 < G.abs v r := by rw [map_div₀, one_lt_div ha]; exact h₃
  have hr' : G.abs v r < c := by
    rw [map_div₀, div_lt_iff₀ ha]
    exact h₄.trans_lt ((div_lt_iff₀' hc').mp h₁)
  obtain ⟨z, h₅, h₆⟩ := near (div_lt_self pos hr)
  refine ⟨r * z, ?_⟩
  rw [map_mul]
  exact ⟨((div_lt_iff₀' (zero_lt_one.trans hr)).mp h₅).le,
    (mul_le_mul_of_nonneg_left h₆ ((G.abs v).nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hr' pos)⟩

lemma IsPolar.preserve (hp : G.IsPolar τ v p) (d : Derivation k K K) (hd : p d ≤ 1)
    (x : K) (hx : G.abs v x ≤ 1) : G.abs v (d x) ≤ 1 := by
  rw [← pair_D]
  exact (hp d 1).mp hd _ (lat_mem_D hx)

lemma IsPolar.bracket (hp : G.IsPolar τ v p) (d e : Derivation k K K)
    (hd : p d ≤ 1) (he : p e ≤ 1) : p ⁅d, e⁆ ≤ 1 := by
  refine (hp.test _ 1).mpr fun x hx => ?_
  have comm : ⁅d, e⁆ x / x = d (e x / x) - e (d x / x) := by
    simp only [Derivation.commutator_apply, div_eq_mul_inv, Derivation.leibniz,
      Derivation.leibniz_inv, smul_eq_mul]
    ring
  rw [comm]
  exact (G.localO v).sub_mem
    (hp.preserve d hd _ ((hp.test e 1).mp he x hx))
    (hp.preserve e he _ ((hp.test d 1).mp hd x hx))

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
