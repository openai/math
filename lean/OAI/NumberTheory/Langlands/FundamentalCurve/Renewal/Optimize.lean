module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Contraction
public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SkewOp

/-!
# Bessel and its saturation: Hilbert-space optimization

Optimize a mixed degree inequality in two ways. Isolate the finite sum using only
lists (no general Hilbert–Schmidt operators). In both cases we only need to test a
diagonal matrix with rational entries.

* Bessel: horizontal vectors chosen as `M e_i`, inequality gives
  `(∑ i, ‖M e_i‖²)/4 ≤ E`.
* Saturation: amplitude approaches an isometry on a block (`HasWaves`), and we
  hit equality in all four contractions. Thus the skew operator acts isometrically
  there and commutes with motions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open Filter
open scoped InnerProductSpace Topology

attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Four correlations. -/
def four (s : SkewOp E) (a : Q4 → ι → ι → ℝ) (v : ι → E) : ℝ :=
  ∑ q, correlate (a q) v (s.L q ∘ v)

/-- The diagonal test of fc:ht:sharp, with mixed coefficients -1/4 on the
diagonal. Here `cross` is the linear contribution from slot degrees. -/
def Test (s : SkewOp E) (a : Q4 → ι → ι → ℝ) (v : ι → E) (cost cross : ℝ) : Prop :=
  (∀ q, Contractive (a q)) ∧ 0 ≤ cost - cross / 2 + four s a v / 16

variable {s : SkewOp E} {a : Q4 → ι → ι → ℝ} {v : ι → E} {cost cross : ℝ}

theorem four_le (s : SkewOp E) (ha : ∀ q, Contractive (a q)) (v : ι → E) :
    four s a v ≤ 4 * ∑ i, ‖v i‖^2 := by
  calc
    _ ≤ ∑ _q : Q4, ∑ i, ‖v i‖^2 :=
      Finset.sum_le_sum fun q _ => (ha q).correlate_le _ _ (fun i => s.L_norm_le q (v i))
    _ = _ := by simp [Q4.card]

/-- Bessel optimization. -/
theorem Test.bessel (h : Test s a v cost cross)
    (hv : (∑ i, ‖v i‖^2) = cross) :
    cross ≤ 4 * cost := by
  have hf := four_le s h.1 v
  rw [hv] at hf
  linarith [h.2]

/-- Saturation at an optimum. -/
theorem Test.actions (h : Test s a v cost cross)
    (hv : (∑ i, ‖v i‖^2) = cross) (he : cross = 4 * cost) (q : Q4) (i : ι) :
    s.L q (v i) = ∑ j, a q i j • v j ∧ ‖s.L q (v i)‖ = ‖v i‖ := by
  have hf : four s a v = 4 * ∑ i, ‖v i‖^2 := by
    linarith [h.2, four_le s h.1 v]
  have hallsum : four s a v = ∑ _q : Q4, ∑ i, ‖v i‖^2 := by rw [hf]; simp [Q4.card]
  have hb (q) : correlate (a q) v (s.L q ∘ v) ≤ ∑ i, ‖v i‖^2 :=
    (h.1 q).correlate_le _ _ (fun i => s.L_norm_le q (v i))
  exact (h.1 q).of_eq_correlate v (s.L q ∘ v) (fun i => s.L_norm_le q (v i))
    ((Finset.sum_eq_sum_iff_of_le fun q _ => hb q).mp hallsum q (Finset.mem_univ q)) i

theorem Test.limit {costs crosses : ℕ → ℝ} (h : ∀ n, Test s a v (costs n) (crosses n))
    (h₁ : Tendsto costs atTop (𝓝 cost))
    (h₂ : Tendsto crosses atTop (𝓝 cross)) :
    Test s a v cost cross :=
  ⟨(h 0).1, ge_of_tendsto' ((h₁.sub (h₂.div_const _)).add tendsto_const_nhds)
    (fun n => (h n).2)⟩

theorem four_smul (s : SkewOp E) (a : Q4 → ι → ι → ℝ) (v : ι → E) (c : ℝ) :
    four s a (c • v) = c^2 * four s a v := by
  simp only [four, correlate, Function.comp_apply, Pi.smul_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem Test.unscale {c : ℝ} (hc : 0 < c)
    (h : Test s a (c • v) (c^2 * cost) (c^2 * cross)) :
    Test s a v cost cross := by
  refine ⟨h.1, nonneg_of_mul_nonneg_right ?_ (pow_pos hc 2)⟩
  have he := h.2
  rw [four_smul] at he
  linarith

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (V : HilbRep (TimeGroup G))
  (Reg : Profile G → Prop) (price : Profile G → ℝ)
  (j : V →ₗᵢ[ℂ] E)

/-- Analytic tests obtainable from a single renewal in the original setting. -/
def Tests (s : SkewOp E) (a : Q4 → ι → ι → ℝ) (e : ι → V) : Prop :=
  ∀ p, Reg p → ∀ v : ι → V,
    Test s a (j ∘ v) (price p) (∑ i, ⟪p.mean V (e i), v i⟫_ℝ)

variable {V Reg price j} {e : ι → V}

theorem Tests.actions (h : Tests V Reg price j s a e)
    (hV : V.Unitary)
    (hw : V.HasWaves Reg price e)
    (he : Orthonormal ℝ e)
    (q : Q4) (z) (i : ι) :
    s.L q (j (V.ρ z (e i))) = ∑ k, a q i k • j (V.ρ z (e k)) ∧
      ‖s.L q (j (V.ρ z (e i)))‖ = ‖j (V.ρ z (e i))‖ := by
  obtain ⟨p,hp,hc,ha⟩ := hw z
  let v (i) := V.ρ z (e i)
  have hv (i) : ‖v i‖ = 1 := (hV ..).trans (he.norm_eq_one _)
  have hl : Tendsto (fun n => ∑ i, ⟪(p n).mean V (e i), v i⟫_ℝ) atTop
      (𝓝 (Fintype.card ι : ℝ)) := by
    have hcard : (Fintype.card ι : ℝ) = ∑ i, ⟪v i, v i⟫_ℝ := by
      simp [hv]
    rw [hcard]
    exact tendsto_finsetSum _ fun i _ => (ha i).inner tendsto_const_nhds
  have ht := Test.limit (fun n => h (p n) (hp n) v) hc hl
  exact ht.actions (by simp [hv]) (by ring) q i

theorem Tests.good (h : Tests V Reg price j s a e)
    (hV : V.Unitary)
    (hw : V.HasWaves Reg price e)
    (he : Orthonormal ℝ e)
    (i : ι) :
    s.Good j (⇑V.ρ) (e i) := by
  have h₁ := h.actions hV hw he .j 1 i
  simp only [map_one, one_apply_eq_self, SkewOp.L_j] at h₁
  refine ⟨h₁.2, ∑ k, a .j i k • e k, ?_, ?_⟩
  · rw [h₁.1, map_sum]; simp only [← Complex.coe_smul, map_smul]
  · intro z
    rw [map_sum, map_sum]
    simpa only [← Complex.coe_smul, map_smul, SkewOp.L_j] using (h.actions hV hw he .j z i).1

theorem saturation
    (hV : V.Unitary)
    (ht : ∀ (ι : Type) [Fintype ι] (e : ι → V), Orthonormal ℝ e →
      ∃ a, Tests V Reg price j s a e)
    (hw : V.DenseWaves Reg price) :
    ∃ Q : QuatStr V, s.Fits j Q ∧ ∀ z x, Q.J (V.ρ z x) = V.ρ z (Q.J x) := by
  apply s.of_dense
  intro S hc h
  apply hw S hc
  intro ι _ e he hw i
  obtain ⟨a,ha⟩ := ht ι e he
  exact h _ (ha.good hV hw he i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
