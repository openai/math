module

public import OAI.NumberTheory.Vojta.Geometry.Slope.JacobianControl
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.UnitCriterion
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Arith.Gauge.Det

/-!
# Determinant bounds via the LogJac upper envelope

The LogJac hypothesis controls Jacobian integrals with arbitrary local choices
among finitely many dlog-coordinate charts. We need a common upper envelope to
work with *all* dlog coordinates at once. Countability and monotone convergence
suffice (`LogJac.envelope_raw`).

To control tangent slopes we test against all dlogs at places with zero
step, and against dlogs of *units* at places with positive step.
`LogJac.detBound` proves that this choice works on all cotangent subspaces
spanned by exact differentials. The dlog isometry immediately lets us bound
determinants by exp(g + τ) where g is the envelope. The improvement to
exp(g) comes from the step condition and valuative residues; see `sharpen`
and `unit_of_lat_mem` below.
-/

@[expose] public section
noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

variable {V : Type} [MeasurableSpace V]

/-- Monotone convergence variant. -/
lemma upper_envelope {ι : Type} [Countable ι] {μ : Measure V} {f : ι → V → ℝ}
    (hf : ∀ i, Integrable (f i) μ)
    (h : ∀ (s : Finset ι), ∀ hs : s.Nonempty, ∫ v, s.sup' hs f v ∂μ ≤ 0) :
    ∃ g : V → ℝ, Integrable g μ ∧ (∫ v, g v ∂μ) ≤ 0 ∧ ∀ᵐ v ∂μ, ∀ i, f i v ≤ g v := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, integrable_zero _ _ _, by simp, by simp⟩
  let a := Classical.ofNonempty (α := ι)
  let B := - ∫ v, f a v ∂μ
  have hB : 0 ≤ B := neg_nonneg.mpr <| by simpa using h {a} (by simp)
  let d (s : Finset ι) : V → ℝ := (insert a s).sup' (by simp) f - f a
  let e (s : Finset ι) v := ENNReal.ofReal (d s v)
  let u v := ⨆ s, e s v
  have hi (s : Finset ι) (hs : s.Nonempty) : Integrable (s.sup' hs f) μ :=
    Finset.sup'_induction hs f (p := fun g => Integrable g μ)
      (fun _ h₁ _ h₂ => h₁.sup h₂) (fun i _ => hf i)
  have hd s : Integrable (d s) μ := (hi _ _).sub (hf a)
  have he s : AEMeasurable (e s) μ := (hd s).aemeasurable.ennreal_ofReal
  have hm : Monotone e := by
    intro s t hst v
    apply ENNReal.ofReal_le_ofReal
    exact (sub_le_sub_right
      (Finset.sup'_mono f (Finset.insert_subset_insert a hst) (by simp)) (f a) v)
  have hub : (∫⁻ v, u v ∂μ) ≤ ENNReal.ofReal B := by
    dsimp [u]
    rw [lintegral_iSup_directed he hm.directed_le]
    refine iSup_le fun s => ?_
    have nn : 0 ≤ d s := sub_nonneg.mpr (Finset.le_sup' f (Finset.mem_insert_self ..))
    rw [← ofReal_integral_eq_lintegral_ofReal (hd s) (Filter.Eventually.of_forall nn)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub' (hi _ _) (hf a)]
    simpa only [B, zero_sub] using sub_le_sub_right (h (insert a s) (by simp)) (∫ v, f a v ∂μ)
  have fin := (hub.trans_lt ENNReal.ofReal_lt_top).ne
  have hu := AEMeasurable.iSup he
  have real := integrable_toReal_of_lintegral_ne_top hu fin
  refine ⟨fun v => (u v).toReal + f a v, real.add (hf a), ?_, ?_⟩
  · rw [integral_add real (hf a), integral_toReal hu (ae_lt_top' hu fin)]
    simpa [B] using add_le_add_left (ENNReal.toReal_le_of_le_ofReal hB hub) (∫ v, f a v ∂μ)
  filter_upwards [ae_lt_top' hu fin] with v hv i
  rw [← sub_le_iff_le_add]
  refine (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp ?_
  refine le_trans ?_ (le_iSup _ ({i} : Finset ι))
  exact ENNReal.ofReal_le_ofReal
    (sub_le_sub_right (Finset.le_sup' f (by simp : i ∈ insert a ({i} : Finset ι)) v) _)

variable {K ι : Type} [Field K] [Fintype ι]
  {G : GloballyValuedField K V} {τ : V → ℝ}

lemma Steps.cost (h : G.Steps τ) :
    ∀ᵐ v ∂G.μ, ∀ x : K, x ≠ 0 → G.abs v x ≠ 1 → τ v ≤ |Real.log (G.abs v x)| := by
  filter_upwards [h.discrete] with v hv x hx h1
  rcases hv x with hx₁ | hx₁
  · have hi := hv x⁻¹
    rw [map_inv₀, Real.log_inv] at hi
    rcases hi with hi | hi
    · exact (h1 (by
        rw [← Real.exp_log ((G.abs v).pos hx),
          le_antisymm hx₁ (neg_nonpos.mp hi), Real.exp_zero])).elim
    exact hi.trans (neg_le_abs _)
  exact hx₁.trans (le_abs_self _)

/-- Integrability requires excluding identically zero coordinates. -/
lemma Steps.integrable_charge (h : G.Steps τ) (y : ι → K) (hy : ∀ i, y i ≠ 0) :
    Integrable (fun v => if ∀ i, G.abs v (y i) = 1 then 0 else τ v) G.μ := by
  let s v := ∑ i, |Real.log (G.abs v (y i))|
  have hs : Integrable s G.μ := integrable_finsetSum _ fun _ _ => (G.integrable _).abs
  have hm : Integrable (fun v => min (s v) (τ v)) G.μ := by
    refine hs.mono' ((hs.aemeasurable.min h.meas).aestronglyMeasurable) ?_
    filter_upwards [h.nonneg] with v hv
    rw [Real.norm_of_nonneg (le_min (Finset.sum_nonneg fun _ _ => abs_nonneg _) hv)]
    exact min_le_left ..
  apply hm.congr
  filter_upwards [h.nonneg, h.cost] with v hv hc
  split
  · rename_i h1; simp [s, h1, hv]
  · rename_i h1
    obtain ⟨i, hi⟩ := not_forall.mp h1
    exact min_eq_right ((hc _ (hy _) hi).trans
      (Finset.single_le_sum (f := fun j => |Real.log (G.abs v (y j))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

variable {k : Type} [Field k] [Algebra k K] [DecidableEq ι]

lemma LogJac.envelope_raw [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (E : IntermediateField k K) (x : ι → E)
    (hx : AlgebraicIndependent k x)
    (hgen : IntermediateField.adjoin k (Set.range x) = ⊤)
    (b : Basis ι E Ω[E⁄k]) :
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ y : ι → E,
        G.abs v (b.det (fun i => dlog k (y i)) : K) ≤
          Real.exp (g v + if ∀ i, G.abs v (y i : K) = 1 then 0 else τ v) := by
  let Good (y : ι → E) := b.det (fun i => dlog k (y i)) ≠ 0
  have nz (y : Subtype Good) (i : ι) : y.val i ≠ 0 := by
    intro h
    exact y.2 (b.det.map_coord_zero i (by simp [h]))
  let f (y : Subtype Good) := G.logJacAt τ b y.val
  have hf y : Integrable (f y) G.μ :=
    (G.integrable _).sub (hs.integrable_charge _ (fun i => by exact_mod_cast nz y i))

  have hs' (s : Finset (Subtype Good)) (h : s.Nonempty) :
      ∫ v, s.sup' h f v ∂G.μ ≤ 0 := by
    have : Nonempty s := h.coe_sort
    have ineq := hj E ι x hx hgen b s
      (fun y => y.val.val) (fun y => nz y.val) (fun y => y.val.property)
    have eq (v : V) : s.sup' h f v = ⨆ y : s, f y.val v := by
      rw [Finset.sup'_apply]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun y hy =>
          le_ciSup (f := fun y : s => f y.val v) (Set.finite_range _).bddAbove ⟨y, hy⟩)
      · exact ciSup_le (fun y => Finset.le_sup' (fun i => f i v) y.property)
    simp_rw [eq]
    exact ineq
  obtain ⟨g, hg, hi, hh⟩ := upper_envelope hf hs'
  refine ⟨g, hg, hi, ?_⟩
  filter_upwards [hh] with v hv y
  by_cases hy : b.det (fun i => dlog k (y i)) = 0
  · rw [hy]; simpa using Real.exp_nonneg _
  · exact (Real.log_le_iff_le_exp ((G.abs v).pos (by exact_mod_cast hy))).mp
      (sub_le_iff_le_add.mp (hv ⟨y, hy⟩))

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

namespace OAI.NumberTheory.Vojta.Geometry.GloballyValuedField

/-! ## Eliminating the step loss on a subspace -/

open KaehlerDifferential

variable {V K k ι U : Type} [MeasurableSpace V] [Field K] [Field k] [Algebra k K]
  [AddCommGroup U] [Module K U]

/-- Valuation ring. -/
def localO (G : GloballyValuedField K V) (v : V) : ValuationSubring K :=
  (OAI.NumberTheory.Transcendence.Gauss.toValuation (G.abs v) (G.nonarch v)).valuationSubring

variable (k) in
/-- The cotangent unit probes for our tangent metric. A step of zero
permits arbitrary dlogs; with a positive step we use dlogs of units only. -/
def lat (G : GloballyValuedField K V) (τ : V → ℝ) (v : V) : Submodule (G.localO v) Ω[K⁄k] :=
  Submodule.span _ (dlog k '' {x | τ v = 0 ∨ G.abs v x = 1})

variable {G : GloballyValuedField K V} {τ : V → ℝ} {v : V}

lemma localO_mem {x : K} : x ∈ G.localO v ↔ G.abs v x ≤ 1 := Iff.rfl

lemma lat_mem {x : K} (hx : τ v = 0 ∨ G.abs v x = 1) :
    dlog k x ∈ G.lat k τ v :=
  Submodule.subset_span ⟨x, hx, rfl⟩

lemma abs_sum_le_max {s : Finset ι} {f : ι → K} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, G.abs v (f i) ≤ c) :
    G.abs v (∑ i ∈ s, f i) ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact ((G.nonarch v).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

variable [Fintype ι]

lemma bound_span_range {E : Type} (u : E → U) (f : MultilinearMap K (fun _ : ι => U) K)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ι → E, G.abs v (f (u ∘ y)) ≤ c)
    (w : ι → U) (hw : ∀ i, w i ∈ Submodule.span (G.localO v) (Set.range u)) :
    G.abs v (f w) ≤ c := by
  classical
  rw [← Set.image_univ] at hw
  choose t _ a ha using fun i => (Submodule.mem_span_image_iff_exists_fun _).mp (hw i)
  change ∀ i, ∑ j, (a i j : K) • u j = w i at ha
  rw [← funext ha, f.map_sum]
  refine abs_sum_le_max hc fun r _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, map_mul, map_prod]
  refine (mul_le_of_le_one_left ((G.abs v).nonneg _) ?_).trans (h _)
  exact Finset.prod_le_one₀ (fun _ _ => (G.abs v).nonneg _) (fun _ _ => (a _ _).property)

variable [DecidableEq ι]

lemma cramer_bound (L : Submodule (G.localO v) U) (b : Basis ι K U)
    {c : ℝ} (hc : ∀ w : ι → U, (∀ i, w i ∈ L) → G.abs v (b.det w) ≤ c)
    (a : Basis ι K U) (ha : ∀ i, a i ∈ L)
    {x : U} (hx : x ∈ L) (i : ι) :
    G.abs v (b.det a) * G.abs v (a.repr x i) ≤ c := by
  have h := hc (Function.update (⇑a) i x) (fun j => by
    rw [Function.update_apply]
    split
    · exact hx
    · exact ha _)
  rwa [b.det.eq_smul_basis_det a, AlternatingMap.smul_apply,
       OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, smul_eq_mul, map_mul] at h

/-- Eliminating a one-step loss: suppose `L` is contained in the module
generated by `u`, and among `u` we have determinant bound exp(c+d)
where d is at most a valuation step, improved to exp(c) among the `u`
in `L`. Then the sharp bound exp(c) holds on all of `L`.

Indeed, if a basis in `L` gives determinant too large, apply Cramer
to expand each generator in that basis: coefficients are < exp(d)
in absolute value, hence integral by the step condition. So every
generator belongs to `L` and multilinearity concludes. -/
lemma sharpen {E : Type} (u : E → U) (L : Submodule (G.localO v) U) (b : Basis ι K U)
    (hL : L ≤ Submodule.span (G.localO v) (Set.range u))
    (c d : ℝ)
    (gap : ∀ x : K, Real.log (G.abs v x) ≤ 0 ∨ d ≤ Real.log (G.abs v x))
    (cheap : ∀ y : ι → E, G.abs v (b.det (u ∘ y)) ≤ Real.exp (c + d))
    (sharp : ∀ y : ι → E, (∀ i, u (y i) ∈ L) → G.abs v (b.det (u ∘ y)) ≤ Real.exp c)
    (w : ι → U) (hw : ∀ i, w i ∈ L) :
    G.abs v (b.det w) ≤ Real.exp c := by
  by_contra! bad
  obtain ⟨a, rfl⟩ := OAI.NumberTheory.Transcendence.Arith.Gauge.exists_basis_det b
    ((map_ne_zero _).mp ((Real.exp_nonneg _).trans_lt bad).ne')
  let h := bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _) cheap
  have mem (y : E) : u y ∈ L := by
    rw [← a.sum_repr (u y)]
    refine L.sum_mem fun i _ => ?_
    let x := a.repr (u y) i
    suffices hx : G.abs v x ≤ 1 from L.smul_mem (⟨x, hx⟩ : G.localO v) (hw i)
    by_contra! hx
    have hlog := (gap x).resolve_left (Real.log_pos hx).not_ge
    apply not_lt_of_ge (cramer_bound _ b h a (fun j => hL (hw j))
      (Submodule.subset_span ⟨y, rfl⟩) i)
    rw [Real.exp_add]
    exact mul_lt_mul bad ((Real.le_log_iff_exp_le (zero_lt_one.trans hx)).mp hlog)
      (Real.exp_pos _) ((G.abs v).nonneg _)
  exact bad.not_ge <| bound_span_range u b.det.toMultilinearMap (Real.exp_nonneg _)
    (fun y => sharp y (fun _ => mem _)) a (fun i => hL (hw i))

variable {E : IntermediateField k K}

/-- Lift the chart elements through `f`, recording change of determinant coordinates. -/
lemma chart_lift (f : U →ₗ[K] Ω[K⁄k]) (b : Basis ι K U) (b' : Basis ι E Ω[E⁄k])
    (hb : ∀ i, f (b i) = map k k E K (b' i)) :
    ∃ u : E → U, (∀ y, f (u y) = dlog k (y : K)) ∧
      ∀ y : ι → E, b.det (u ∘ y) = (b'.det (fun i => dlog k (y i)) : K) := by
  let u y := b.equivFun.symm (fun i => algebraMap E K (b'.repr (dlog k y) i))
  refine ⟨u, fun y => ?_, fun y => ?_⟩
  · rw [← IntermediateField.algebraMap_apply, ← map_dlog]
    unfold u
    rw [Basis.equivFun_symm_apply, map_sum]
    simp_rw [map_smul, hb, IsScalarTower.algebraMap_smul]
    have h := congrArg (map k k E K) (b'.sum_repr (dlog k y))
    rw [map_sum] at h
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    exact ((map k k E K).map_smul _ _).symm
  · rw [Basis.det_apply, Basis.det_apply, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, ← Basis.equivFun_apply]
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    rfl

variable [CharZero k]

omit [DecidableEq ι] in
lemma lat_comap_le (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (f : U →ₗ[K] Ω[K⁄k]) (hf : Function.Injective f)
    (b : Basis ι K U) (x : ι → E) (hb : ∀ i, f (b i) = D k K (x i : K))
    (u : E → U) (hu : ∀ y, f (u y) = dlog k (y : K)) :
    (G.lat k τ v).comap (f.restrictScalars (G.localO v)) ≤
      Submodule.span (G.localO v) (Set.range u) := by
  let F := f.restrictScalars (G.localO v)
  have eq : F ∘ u = fun y => dlog k (algebraMap E K y) := funext hu
  apply (Submodule.map_le_map_iff_of_injective (f := F) hf ..).mp
  rw [Submodule.map_span, ← Set.range_comp, eq]
  rintro _ ⟨w, hw, rfl⟩
  apply iso.restrict k E (G.localO v) hk (f w)
  · exact (Submodule.span_mono (Set.image_subset_range _ _) : G.lat k τ v ≤ _) hw
  · rw [← b.sum_repr w, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hb, ← self_smul_dlog]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x i, rfl⟩))

lemma unit_of_lat_mem (iso : DlogIsometry) (hk : ∀ z, algebraMap k K z ∈ G.localO v)
    (hτ : τ v ≠ 0) {y : K} (hy : y ≠ 0) (hw : dlog k y ∈ G.lat k τ v) :
    G.abs v y = 1 := by
  have h : G.lat k τ v ≤
      Submodule.span (G.localO v) (dlog k '' {x | x ∈ G.localO v ∧ x⁻¹ ∈ G.localO v}) := by
    refine Submodule.span_mono (Set.image_mono ?_)
    intro x (hx : τ v = 0 ∨ G.abs v x = 1)
    simp [localO_mem, hx.resolve_left hτ]
  have hu := iso.unit k (G.localO v) hk y (h hw)
  rw [localO_mem, localO_mem, map_inv₀, inv_le_one₀ ((G.abs v).pos hy)] at hu
  exact le_antisymm hu.1 hu.2

variable (k) in
/-- Determinant control of every intersection lattice along an independent tuple. -/
def DetBound (G : GloballyValuedField K V) (τ : V → ℝ) : Prop :=
  ∀ {ι U : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup U] [Module K U]
    {t : ι → K}, AlgebraicIndependent k t →
    ∀ (b : Basis ι K U) (f : U →ₗ[K] Ω[K⁄k]), Function.Injective f →
    (∀ i, f (b i) = D k K (t i)) →
    ∃ g : V → ℝ, Integrable g G.μ ∧ (∫ v, g v ∂G.μ) ≤ 0 ∧
      ∀ᵐ v ∂G.μ, ∀ w : ι → U, (∀ i, f (w i) ∈ G.lat k τ v) →
        G.abs v (b.det w) ≤ Real.exp (g v)

open IntermediateField OAI.NumberTheory.Transcendence.Fields in
lemma LogJac.detBound [Countable K] (hj : G.LogJac k τ) (hs : G.Steps τ)
    (hk : ∀ᵐ v ∂G.μ, ∀ z, G.abs v (algebraMap k K z) ≤ 1)
    (iso : DlogIsometry) :
    G.DetBound k τ := by
  intro I M _ _ _ _ t ht b f hf hb
  let F := adjoin k (Set.range t)
  let x (i : I) : F := ⟨t i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hx : AlgebraicIndependent k x := .of_comp F.val ht
  have ha : adjoin k (Set.range x) = ⊤ := by
    apply lift_injective F
    rw [lift_top, lift_adjoin, ← Set.range_comp]
    rfl
  have htb : IsTranscendenceBasis k x := tb_iff.mpr ⟨hx, top_unique (ha.ge.trans (le_acl _))⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let b' := kaehlerBasis htb
  obtain ⟨u, hu, hd⟩ := chart_lift f b b' (fun i => by
    rw [hb, kaehlerBasis_apply, map_D]; rfl)
  obtain ⟨g, hgi, hgn, hg⟩ := hj.envelope_raw hs F x hx ha b'
  refine ⟨g, hgi, hgn, ?_⟩
  filter_upwards [hg, hk, hs.nonneg, hs.discrete] with v hv hk' hτ gap w hw
  refine sharpen u _ b (lat_comap_le iso hk' f hf b x hb u hu) _ _ gap ?_ ?_ w hw
  · intro y
    rw [hd]
    refine (hv y).trans (Real.exp_le_exp.mpr (add_le_add (le_refl _) ?_))
    split <;> first | assumption | exact le_refl _
  · intro y hy
    rw [hd]
    by_cases hz : ∃ i, y i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [b'.det.map_coord_zero i (by simp [hi])]
      simpa using Real.exp_nonneg _
    refine (hv y).trans (Real.exp_le_exp.mpr ?_)
    by_cases h : τ v = 0
    · simp [h]
    have hu' (i) : G.abs v (y i : K) = 1 := by
      apply unit_of_lat_mem iso hk' h
      · exact_mod_cast not_exists.mp hz i
      rw [← hu]
      exact hy i
    rw [ite_eq_left hu', add_zero]

end OAI.NumberTheory.Vojta.Geometry.GloballyValuedField
