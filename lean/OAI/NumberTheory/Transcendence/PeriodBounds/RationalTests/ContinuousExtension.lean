module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.EnvelopeProperties
import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.LocalCosts
import OAI.NumberTheory.Transcendence.VolumeComparison.OperatorBound
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale

/-!
## Proof of ExtendsPrices

Extend into continuous functions of admissible prices. This
gives immediate joint continuity on the other side.

Adapting `Schanuel.ThermalPrice.ContinuousExtension` (including
`extend_aux` into continuous functions, estimate of
`LocalPrice.ext_On`, Lens transfers, and `quote_points`)
and `Schanuel.ThermalPrice.Kernel` (`pure_approx`).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.After

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}
open Filter Topology NumberField

variable [NumberField K] {E : Type} [NormedField E]
variable {B : ConicProfile K} {v : Place K} {t : ℝ} {s : Finset Plane}
  {σ : K →+* E} {T : Tests E}

private structure PriceExtension (B : ConicProfile K) (v : Place K) (t : ℝ) (s : Finset Plane)
    (σ : K →+* E) (T : Tests E) : Prop where
  market : Market B v t
  ht : 0 < t
  dense : DenseRange σ
  norm (k) : ‖σ k‖ = v.abv k
  vector {X : Type} [Fintype X] (x : X → K) :
    T.vector (σ ∘ x) = F v x
  operator {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y K) :
    T.operator (M.map σ) = op v M
  cv (X : Type) [Fintype X] : Continuous (T.vector (X := X))
  co (X Y : Type) [Fintype X] [Fintype Y] : Continuous (T.operator (X := X) (Y := Y))

variable (R : PriceExtension B v t s σ T)

section
variable [Envelope] [IsTotallyComplex K]

private lemma arch {a : InfinitePlace K} {σ : K →+* ℂ} (ht : 0 < t)
    (hd : DenseRange σ) (hn : ∀ k, ‖σ k‖ = a k) :
    PriceExtension B (.inf a) t s σ .arch where
  market := Envelope.law B _ ht
  ht := ht
  dense := hd
  norm := hn
  vector x := by
    -- As F_inf
    change eu _ = _
    rw [← Real.sqrt_sq (eu_nonneg _), eu_sq]
    simp [F, hn]
    rfl
  operator M :=
    (VolumeComparison.opNorm_none _).symm.trans (VolumeComparison.opNorm_place M none
      fun k => (hn k).trans (a.norm_embedding_eq k).symm)
  cv _ := continuous_eu
  co _ _ := (VolumeComparison.continuous_opNorm none).congr (fun _ => VolumeComparison.opNorm_none _)

private lemma finite [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue E] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm E] {c : FinPlace K}
    (ht : 0 < t) (hd : DenseRange σ) (hn : ∀ k, ‖σ k‖ = c.abv k) :
    PriceExtension B (.fin c) t s σ (.finite E) := by
  let := nv c
  have h : ∀ k, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (σ k) = OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν k := fun k => (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm.eq _).trans (hn k)
  exact
    { market := Envelope.law B _ ht
      ht := ht
      dense := hd
      norm := hn
      vector := fun _ => (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_map σ h _).trans (F_fin ..).symm
      operator := fun M => (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.vectorSupNorm_map σ h (vec M)).trans (op_fin ..).symm
      cv := fun _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.continuous_vectorSupNorm
      co := fun _ _ _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.continuous_matrixMaxNorm }
end

/-! ### Extension -/

private lemma extend_aux {A D : Type} [NormedAddCommGroup D] {e : A → D}
    (he : DenseRange e) {g : D → ℝ} (hg : Tendsto g (𝓝 0) (𝓝 0))
    {U : Type*} [MetricSpace U] [CompleteSpace U] {f : A → U}
    (hf : ∀ x y, dist (f x) (f y) ≤ g (e x - e y)) :
    ∃ F : D → U, Continuous F ∧ ∀ x, F (e x) = f x := by
  let := UniformSpace.comap e inferInstance
  have ie : IsUniformInducing e := ⟨rfl⟩
  have sub : Tendsto (fun x : A × A => e x.1 - e x.2) (uniformity A) (𝓝 0) := by
    have h := ie.uniformContinuous
    unfold UniformContinuous at h
    rw [uniformity_eq_comap_nhds_zero_swapped D, tendsto_comap_iff] at h
    exact h
  have uc : UniformContinuous f := by
    apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hf ..) (hg.comp sub)
  exact ⟨_, (uniformContinuous_uniformly_extend ie he uc).continuous,
    uniformly_extend_of_ind ie he uc⟩

local notation "w" => width s + t

section
include R

private lemma PriceExtension.dv (X : Type) : DenseRange (fun x : X → K => σ ∘ x) :=
  DenseRange.piMap fun _ => R.dense

variable [Fintype X] [Nonempty X]

private lemma modulus (p : Ad B v t s) (L : Layout Plane X)
    (hL : L.supp ⊆ s) (x y : X → K) :
    let q := p.val
    |q.ρ L x ^ w⁻¹ - q.ρ L y ^ w⁻¹| ≤ q.ρ L (x-y) ^ w⁻¹ ∧
      q.ρ L (x-y) ^ w⁻¹ ≤ (2 ^ (B.z.overhead s * bits X)) ^ w⁻¹ *
        T.vector (σ ∘ (x-y)) ^ (t/w) := by
  have hw := span_pos R.ht s
  intro q
  constructor
  · have sub x y : q.ρ L x ^ w⁻¹ - q.ρ L y ^ w⁻¹ ≤ q.ρ L (x-y) ^ w⁻¹ := by
      rw [sub_le_iff_le_add]
      simpa [Fin.sum_univ_two] using p.property.adds L hL ![x-y, y]
    have neg : q.ρ L (x-y) = q.ρ L (y-x) := by
      simpa using (p.property.trust R.ht).smul hL (-1) (y-x)
    exact abs_le'.mpr ⟨sub .., by rw [neg_sub, neg]; exact sub ..⟩
  · rw [R.vector, div_eq_mul_inv, Real.rpow_mul (F_nn ..), ← Real.mul_rpow
      (by positivity) (Real.rpow_nonneg (F_nn ..) _)]
    refine Real.rpow_le_rpow (p.property.nn L _) ?_ (by positivity)
    refine (p.property.le_peak L hL _).trans ((R.market.upper L _).trans ?_)
    exact mul_le_mul_of_nonneg_right (B.z.bound_any hL _) (Real.rpow_nonneg (F_nn ..) _)

end

include R in
private lemma extend_one [Finite X] [Nonempty X] (L : Layout Plane X) :
    ∃ u : Ad B v t s → (X → E) → ℝ, Continuous (Function.uncurry u) ∧
      (L.supp ⊆ s → ∀ p x, u p (σ ∘ x) = p.val.ρ L x) := by
  by_cases hL : L.supp ⊆ s
  swap
  · exact ⟨fun _ _ => 0, continuous_const, fun h => (hL h).elim⟩
  let := Fintype.ofFinite X
  have : CompactSpace (Ad B v t s) :=
    isCompact_iff_compactSpace.mp (R.market.compact s)
  have hw := span_pos R.ht s
  have ht := R.ht
  let f (x : X → K) : C(Ad B v t s, ℝ) :=
    ⟨fun p => p.val.ρ L x ^ w⁻¹,
      ((Slip.continuous_ρ ..).comp continuous_subtype_val).rpow_const
        (fun _ => .inr (by positivity))⟩
  let g (z : X → E) := ((2:ℝ) ^ (B.z.overhead s * bits X)) ^ w⁻¹ *
    T.vector z ^ (t/w)
  have zv : T.vector (0 : X → E) = 0 := by
    rw [show (0 : X → E) = σ ∘ (0 : X → K) by ext; simp, R.vector, F_zero]
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have zg : g 0 = 0 := by
      simp [g, zv, Real.zero_rpow (by positivity : t / w ≠ 0)]
    rw [← zg]
    exact (continuous_const.mul ((R.cv X).rpow_const
      (fun _ => .inr (by positivity)))).tendsto _
  have hf x y : dist (f x) (f y) ≤ g ((σ ∘ x) - (σ ∘ y)) := by
    rw [show (σ ∘ x) - (σ ∘ y) = σ ∘ (x-y) by ext; simp]
    have gn : 0 ≤ g (σ ∘ (x-y)) := by
      unfold g
      rw [R.vector]
      have := F_nn v (x-y)
      positivity
    rw [ContinuousMap.dist_le gn]
    intro p
    rw [Real.dist_eq]
    obtain ⟨h,k⟩ := modulus R p L hL x y
    exact h.trans k
  obtain ⟨u,hu,e⟩ := extend_aux (R.dv X) hg hf
  refine ⟨fun p x => u x p ^ w,
    ((hu.comp continuous_snd).eval continuous_fst).rpow_const (fun _ => .inr hw.le),
    fun _ p x => ?_⟩
  simp only [e]
  exact Real.rpow_inv_rpow (p.property.nn L _) hw.ne'

/-! ### Transfer -/

private structure LocalPriceLift (R : PriceExtension B v t s σ T)
    (p : Ad B v t s) (q : Slip E) : Prop where
  cont {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) :
    Continuous (q.ρ L)
  agree {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X)
      (hL : L.supp ⊆ s) (x) : q.ρ L (σ ∘ x) = p.val.ρ L x

variable {R} {p : Ad B v t s} {q : Slip E} (d : LocalPriceLift R p q)

include d in
private lemma uniform [Fintype X] [Nonempty X] (L : Layout Plane X)
    (hL : L.supp ⊆ s) (x y) :
    |q.ρ L x ^ w⁻¹ - q.ρ L y ^ w⁻¹| ≤ q.ρ L (x - y) ^ w⁻¹ ∧
      q.ρ L (x - y) ^ w⁻¹ ≤ (2 ^ (B.z.overhead s * bits X)) ^ w⁻¹ *
        T.vector (x-y) ^ (t/w) := by
  have ht := R.ht
  have hw := span_pos ht s
  have c := (d.cont L).rpow_const (fun _ => Or.inr (by positivity : 0 ≤ w⁻¹))
  have ca := c.comp (continuous_fst.sub continuous_snd)
  induction x, y using (R.dv X).induction_on₂ with
  | hp =>
    rw [Set.ofPred_and]
    exact (isClosed_le ((c.comp continuous_fst).sub (c.comp continuous_snd)).abs ca).inter
      (isClosed_le ca (continuous_const.mul
        (((R.cv X).comp (continuous_fst.sub continuous_snd)).rpow_const
          (fun _ => .inr (by positivity)))))
  | h x y =>
    rw [d.agree L hL, d.agree L hL, show σ ∘ x - σ ∘ y = σ ∘ (x-y) by ext; simp,
      d.agree L hL]
    exact modulus R p L hL x y

omit [NumberField K] in
private lemma round (hd : DenseRange σ) :
    ∃ g : ℕ → E → K, (∀ n, g n 0 = 0) ∧ ∀ z, Tendsto (fun n => σ (g n z)) atTop (𝓝 z) := by
  choose x hx h using fun z => mem_closure_iff_seq_limit.mp (hd z)
  choose g hg using hx
  refine ⟨fun n z => if z = 0 then 0 else g z n, by simp, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simpa [hz, hg] using h z

omit [NumberField K] in
private lemma pure_approx (hd : DenseRange σ) {L : Layout Plane X} {x} (hx : L.Pure x) :
    ∃ y : ℕ → X → K, Tendsto (fun n => σ ∘ y n) atTop (𝓝 x) ∧ ∀ n, L.Pure (y n) := by
  obtain ⟨j, _, h⟩ := round hd
  obtain ⟨r, a, f, hf, e⟩ := hx
  refine ⟨fun n i => j n a * ∏ k ∈ r, j n (f k i), tendsto_pi_nhds.mpr fun i => ?_,
    fun n => ⟨r, j n a, (fun k i => j n (f k i)),
      (fun k u l h => congrArg _ (hf k u l h)), fun _ => rfl⟩⟩
  simp only [Function.comp_apply, map_mul, map_prod]
  rw [e]
  exact (h _).mul (tendsto_finsetProd _ fun _ _ => h _)

section
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {L : Layout Plane X} {N : Layout Plane Y}

include d

-- As SectorChoice materializing PriceBounds
private lemma transfer_op (hL : L.supp ⊆ s) (hN : N.supp ⊆ s)
    (M : Matrix X Y K) (c : ℝ)
    (h : ∀ y, p.val.ρ L (M *ᵥ y) ≤ c * p.val.ρ N y) (y : Y → E) :
    q.ρ L (M.map σ *ᵥ y) ≤ c * q.ρ N y := by
  refine (R.dv Y).induction_on y (isClosed_le
    ((d.cont L).comp (by fun_prop)) (continuous_const.mul (d.cont N))) fun z => ?_
  rw [show M.map σ *ᵥ (σ ∘ z) = σ ∘ (M *ᵥ z) from (funext (σ.map_mulVec M z)).symm,
    d.agree L hL, d.agree N hN]
  exact h z

private lemma transfer_pure (hL : L.supp ⊆ s) (hN : N.supp ⊆ s)
    (M : Matrix X Y E) (hm : (L.prod N).Pure (vec M)) (y) :
    q.ρ L (M *ᵥ y) ≤ T.operator M ^ t * q.ρ N y := by
  obtain ⟨m, h, pure⟩ := pure_approx R.dense hm
  let A (n : ℕ) : Matrix X Y K := Matrix.of fun i j => m n (i,j)
  have g : Tendsto (fun n => (A n).map σ) atTop (𝓝 M) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mp h (i,j)
  have c : IsClosed {H | q.ρ L (H *ᵥ y) ≤ T.operator H ^ t * q.ρ N y} :=
    isClosed_le ((d.cont L).comp (by fun_prop))
      (((R.co X Y).rpow_const (fun _ => .inr R.ht.le)).mul continuous_const)
  refine c.mem_of_tendsto g (Eventually.of_forall fun n =>
    transfer_op d hL hN (A n) _ ?_ y)
  rw [R.operator]
  exact (p.property.trust R.ht).pure hL hN (pure n) le_rfl

end

private lemma soft_limit [Fintype I] (u : ℝ)
    (a : ℕ → ℝ) (b : ℕ → I → ℝ) (x : ℝ) (y : I → ℝ)
    (ha : Tendsto a atTop (𝓝 x)) (hb : ∀ i, Tendsto (fun n => b n i) atTop (𝓝 (y i)))
    (h : ∀ n, OAI.NumberTheory.Transcendence.TensorRate.SoftEq u (a n) (b n)) : OAI.NumberTheory.Transcendence.TensorRate.SoftEq u x y := by
  by_cases hu : 0 < u
  · simp only [OAI.NumberTheory.Transcendence.TensorRate.SoftEq, ite_eq_left hu] at h ⊢
    have c : Continuous fun r : ℝ => r ^ u⁻¹ :=
      continuous_id.rpow_const fun _ => .inr (by positivity)
    exact tendsto_nhds_unique_of_eventuallyEq ((c.tendsto _).comp ha)
      (tendsto_finsetSum _ fun i _ => (c.tendsto _).comp (hb i)) (Eventually.of_forall h)
  · simp only [OAI.NumberTheory.Transcendence.TensorRate.SoftEq, ite_eq_right hu] at h ⊢
    have g n := (h n _).mp le_rfl
    intro r
    constructor
    · intro e
      exact ⟨(ge_of_tendsto' ha (fun n => (g n).1)).trans e,
        fun i => (le_of_tendsto_of_tendsto' (hb i) ha (fun n => (g n).2 i)).trans e⟩
    · rintro ⟨hr, hi⟩
      refine le_of_forall_gt_imp_ge_of_dense fun z hz => le_of_tendsto ha ?_
      have l : ∀ᶠ n in atTop, ∀ i, b n i ≤ z :=
        eventually_all.mpr fun i => hb i (ge_mem_nhds ((hi i).trans_lt hz))
      exact l.mono fun n hn => (h n _).mpr ⟨hr.trans hz.le, hn⟩

include d in
private lemma transfer_sum [Finite X] [Nonempty X] [Fintype I]
    (L : Layout Plane X) (hL : L.supp ⊆ s) (y : I → X → E)
    (C : ℝ → (I → ℝ) → Prop)
    (hc : ∀ (a : ℕ → ℝ) (b : ℕ → I → ℝ) x z, Tendsto a atTop (𝓝 x) →
      (∀ i, Tendsto (fun n => b n i) atTop (𝓝 (z i))) → (∀ n, C (a n) (b n)) → C x z)
    (h : ∀ z : I → X → K, (∀ i j, y i j = 0 → z i j = 0) →
      C (p.val.ρ L (∑ i, z i)) (fun i => p.val.ρ L (z i))) :
    C (q.ρ L (∑ i, y i)) (fun i => q.ρ L (y i)) := by
  obtain ⟨g, z, hg⟩ := round R.dense
  let f n i j := g n (y i j)
  have l i : Tendsto (fun n => σ ∘ f n i) atTop (𝓝 (y i)) :=
    tendsto_pi_nhds.mpr fun _ => hg _
  refine hc _ (fun n i => q.ρ L (σ ∘ f n i)) _ _
    (((d.cont L).tendsto _).comp (tendsto_finsetSum _ fun i _ => l i))
    (fun i => ((d.cont L).tendsto _).comp (l i)) fun n => ?_
  simp only [Function.comp_apply, ← comp_sum, d.agree L hL]
  exact h _ fun i j e => by simp only [f, e, z]

include d in
private lemma pull [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (hL : L.supp ⊆ s) (N : Layout Plane Y) (hN : N.supp ⊆ s)
    {f : X → Y} (hl : L.Local N f) (hf : Function.Injective f)
    (y : Y → E) (hy : ∀ j, j ∉ Set.range f → y j = 0) :
    q.ρ L (y ∘ f) = q.ρ N y := by
  obtain ⟨g, z, hg⟩ := round R.dense
  have ly : Tendsto (fun n => σ ∘ (g n ∘ y)) atTop (𝓝 y) :=
    tendsto_pi_nhds.mpr fun _ => hg _
  have lx : Tendsto (fun n => σ ∘ ((g n ∘ y) ∘ f)) atTop (𝓝 (y ∘ f)) :=
    tendsto_pi_nhds.mpr fun _ => hg _
  refine tendsto_nhds_unique_of_eventuallyEq (((d.cont L).tendsto _).comp lx)
    (((d.cont N).tendsto _).comp ly) (Eventually.of_forall fun n => ?_)
  rw [Function.comp_apply, Function.comp_apply, d.agree L hL, d.agree N hN]
  exact (p.property.trust R.ht).pull_eq hL hN hl hf _
    fun j hj => by rw [Function.comp_apply, hy j hj, z]

include d in
private lemma times [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (hL : L.supp ⊆ s) (N : Layout Plane Y) (hN : N.supp ⊆ s)
    (a : (X → E) × (Y → E)) :
    q.ρ (L.prod N) (tmul a.1 a.2) = q.ρ L a.1 * q.ρ N a.2 := by
  have c : Continuous fun a : (X → E) × (Y → E) => tmul a.1 a.2 := by
    unfold tmul
    fun_prop
  refine ((R.dv X).prodMap (R.dv Y)).induction_on a (isClosed_eq
    ((d.cont (L.prod N)).comp c)
    (((d.cont L).comp continuous_fst).mul ((d.cont N).comp continuous_snd))) fun b => ?_
  rw [Prod.map_fst, Prod.map_snd, ← comp_tmul, d.agree _ (supports_prod hL hN),
    d.agree L hL, d.agree N hN]
  exact p.property.mul R.ht hL hN _ _

include d in
private lemma scale [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s)
    (a : E × (X → E)) :
    q.ρ L (a.1 • a.2) = ‖a.1‖ ^ t * q.ρ L a.2 := by
  refine (R.dense.prodMap (R.dv X)).induction_on a (isClosed_eq
    ((d.cont L).comp (continuous_fst.smul continuous_snd))
    ((continuous_fst.norm.rpow_const (fun _ => .inr R.ht.le)).mul
      ((d.cont L).comp continuous_snd))) fun b => ?_
  rw [Prod.map_fst, Prod.map_snd, R.norm,
    show σ b.1 • (σ ∘ b.2) = σ ∘ (b.1 • b.2) by ext; simp, d.agree L hL, d.agree L hL]
  exact (p.property.trust R.ht).smul hL _ _

include d in
private lemma lower [Finite X] [Nonempty X] (L : Layout Plane X) (hL : L.supp ⊆ s)
    (x : X → E) (i : X) : ‖x i‖ ^ t ≤ q.ρ L x := by
  refine (R.dv X).induction_on x (isClosed_le
    ((continuous_apply i).norm.rpow_const (fun _ => .inr R.ht.le)) (d.cont L)) fun y => ?_
  simpa only [Function.comp_apply, R.norm, d.agree L hL] using p.property.lower R.ht hL y i

include d in
private lemma melt : ArchLimitData B v t s σ T p.val q where
  extendsPrice := d.agree
  zero {X} _ _ L hL := by
    rw [show (0 : X → E) = σ ∘ (0 : X → K) by ext; simp, d.agree L hL, p.property.zero]
  pos L hL x hx := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) _).trans_le (lower d L hL x i)
  mul L hL N hN x y := times d L hL N hN (x,y)
  smul L hL c x := scale d L hL (c,x)
  adds := by
    intro X I _ _ _ L hL x
    refine transfer_sum d L hL x (fun a b => a ^ w⁻¹ ≤ ∑ i, (b i) ^ w⁻¹) ?_
      (fun z _ => p.property.adds L hL z)
    have c : Continuous fun r : ℝ => r ^ w⁻¹ :=
      continuous_id.rpow_const (fun _ => .inr (inv_pos.mpr (span_pos R.ht s)).le)
    intro a b x z ha hb
    exact le_of_tendsto_of_tendsto' ((c.tendsto _).comp ha)
      (tendsto_finsetSum _ fun i _ => (c.tendsto _).comp (hb i))
  inheritOp L hL N hN M :=
    transfer_op d hL hN M _ (p.property.inheritOp L hL N hN M)
  kernel _ hL _ hN := transfer_pure d hL hN
  pull := pull d
  move {X Z} _ _ _ _ N a b ha hb x := by
    refine (R.dv (X × Z)).induction_on x
      (isClosed_le (d.cont _) (continuous_const.mul (d.cont _))) fun y => ?_
    rw [d.agree _ ha, d.agree _ hb]
    exact (p.property.trust R.ht).move N a b ha hb y
  direct L hL u y := transfer_sum d L hL y _ (soft_limit u)

private lemma flow (R : PriceExtension B v t s σ T) : Flow B v t s σ T := by
  choose u c e using fun (X : Type) [Finite X] [Nonempty X]
    (L : Layout Plane X) => extend_one R L
  let f (p : Ad B v t s) : Slip E := fun j => u _ j.layout p j.val
  have g p : LocalPriceLift R p (f p) :=
    ⟨fun L => (c _ L).comp (continuous_const.prodMk continuous_id),
      fun L hL => e _ L hL p⟩
  refine ⟨f, fun p => melt (g p),
    fun L hL => ⟨c _ L, _, fun p => uniform (g p) L hL⟩⟩

public theorem priceExtension_holds [Envelope] : ExtendsPrices where
  arch _ _ _ ht _ _ hd hn := flow (arch ht hd hn)
  finite _ _ _ ht _ _ _ _ _ _ hd hn := flow (finite ht hd hn)

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.After
