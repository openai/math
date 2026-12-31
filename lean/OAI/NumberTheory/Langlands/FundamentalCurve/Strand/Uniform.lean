module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Focus

/-! Interval-law uniqueness from lower estimates. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

open Filter
open scoped Topology

section Uniform
variable {X : Type*} [MeasurableSpace X] {f : ℝ → X} {μ ν : Measure X} {a b : ℝ}

structure Pays (μ : Measure X) (f : ℝ → X) (a b : ℝ) : Prop where
  total : μ univ = ENNReal.ofReal (b - a)
  low {u v} : a ≤ u → u < v → v ≤ b → ENNReal.ofReal (v-u) ≤ μ (f '' Icc u v)

lemma Pays.finite (p : Pays μ f a b) : IsFiniteMeasure μ :=
  ⟨p.total.trans_lt ENNReal.ofReal_lt_top⟩

lemma Pays.Iic_image (p : Pays μ f a b) (e : MeasurableEmbedding f)
    (hab : a < b) (t : ℝ) :
    μ (f '' Iic t) = ENNReal.ofReal (max a (min b t) - a) := by
  let c := max a (min b t)
  have ac : a ≤ c := le_max_left ..
  have cb : c ≤ b := max_le hab.le (min_le_left ..)
  refine le_antisymm ?_ ?_
  · have rt : ENNReal.ofReal (b - c) ≤ μ (f '' Iic t)ᶜ := by
      rcases cb.eq_or_lt with r|r
      · simp [r]
      have tc : t ≤ c := (min_le_iff.mp (le_max_right a (min b t))).resolve_left r.not_ge
      have tend : Tendsto (fun s => ENNReal.ofReal (b - s)) (𝓝[>] c)
          (𝓝 (ENNReal.ofReal (b-c))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds))
      refine le_of_tendsto tend ?_
      filter_upwards [Ioo_mem_nhdsGT r] with s hs
      refine (p.low (ac.trans hs.1.le) hs.2 le_rfl).trans (measure_mono ?_)
      rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,h⟩
      have : u = z := e.injective h
      exact (tc.trans_lt (hs.1.trans_le hz.1)).not_ge (this ▸ hu)
    apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := b - c))).mp
    refine (add_le_add le_rfl rt).trans ?_
    rw [measure_add_measure_compl (e.measurableSet_image' measurableSet_Iic),
      p.total, ← ENNReal.ofReal_add (sub_nonneg.mpr ac) (sub_nonneg.mpr cb)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · change ENNReal.ofReal (c - a) ≤ _
    rcases ac.eq_or_lt with h|h
    · simp [h]
    have ct : c ≤ t := ((le_max_iff.mp (le_refl c)).resolve_left h.not_ge).trans
      (min_le_right ..)
    exact (p.low le_rfl h cb).trans (measure_mono (image_mono fun _ hz => hz.2.trans ct))

lemma Pays.fixed (p : Pays μ f a b) (e : MeasurableEmbedding f) (hab : a < b) :
    (μ.comap f).map f = μ := by
  rw [e.map_comap]
  have := p.finite
  apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
  rw [Measure.restrict_apply_univ]
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  exact p.total.trans_le ((p.low le_rfl hab le_rfl).trans
    (measure_mono (image_subset_range ..)))

lemma Pays.unique (p : Pays μ f a b) (q : Pays ν f a b)
    (e : MeasurableEmbedding f) (hab : a < b) : μ = ν := by
  rw [← p.fixed e hab, ← q.fixed e hab]
  have := p.finite
  have : IsFiniteMeasure (μ.comap f) :=
    ⟨(e.comap_apply ..).trans_lt (measure_lt_top _ _)⟩
  congr 1
  apply Measure.ext_of_Iic
  intro t
  rw [e.comap_apply, e.comap_apply, p.Iic_image e hab, q.Iic_image e hab]
end Uniform

variable [Grid L] [Subsingleton L.K] [Wind L] [SlopeTensor B.R] [EvalPointKit B.R]
    [HaveSpectrum] [B.Valid] [T.Valid]

lemma PointedStand.stage {p : Set L.Pt → B.R.Place} (h : PointedStand p)
    (w : ∀ v, (B.compact v).weight = 1) : Stage p := by
  refine ⟨h.toStand,?_⟩
  intro V c
  cases c with
  | compact x =>
    rw [h.compact x]
    exact fits_home x (w _)
  | @strip x hx a b hab =>
  let g : ℝ ≃ₜ L.Z :=
    { toFun := fun t => (Multiplicative.ofAdd t,1)
      invFun := fun z => z.1.toAdd
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim ..)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let f : ℝ → L.Pt := fun t => g t • x
  have emb : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap (g.continuous.smul continuous_const)
      (hx.injective.comp g.injective) ((Grid.isOpen x).comp g.isOpenMap)
  have sub (u v : ℝ) : closure (strip x u v) ⊆ f '' Icc u v := by
    refine closure_minimal ?_ (isCompact_Icc.image emb.continuous).isClosed
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨g.symm z, Ioo_subset_Icc_self hz, by simp [f]⟩
  have c := Cell.strip hx hab
  obtain ⟨A⟩ := (h.cheap c).lens c
  refine ⟨A,Pays.unique ?_ ?_ emb.measurableEmbedding hab.1⟩
  · constructor
    · rw [Measure.map_apply A.cont.measurable MeasurableSet.univ, preimage_univ,
        Place.rawLaw_univ, h.weight c, eta_strip hx]
    intro u v au uv vb
    have d := Cell.strip hx (show SmallPair u v from ⟨uv, by linarith [hab.2]⟩)
    have mono : strip x u v ⊆ strip x a b :=
      image_mono (fun _ h => Ioo_subset_Ioo au vb h)
    obtain ⟨D⟩ := (h.cheap d).lens d
    refine le_trans ?_ (A.nested D ((h.cheap c).nest c zero_lt_one d mono) _)
    have e : D.f ⁻¹' (f '' Icc u v) = univ :=
      eq_univ_of_forall fun e => sub u v ((h.bound hx d strip_track).focus d D e)
    rw [Measure.map_apply D.cont.measurable (isCompact_Icc.image emb.continuous).measurableSet,
      e, Place.rawLaw_univ, h.weight d, eta_strip hx]
  · constructor
    · rw [Measure.restrict_apply_univ, eta_strip hx]
    intro u v au uv vb
    rw [Measure.restrict_apply' c.measurable, ← eta_strip hx]
    exact measure_mono (subset_inter (subset_closure.trans (sub u v))
      (image_mono (fun _ h => Ioo_subset_Ioo au vb h)))
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
