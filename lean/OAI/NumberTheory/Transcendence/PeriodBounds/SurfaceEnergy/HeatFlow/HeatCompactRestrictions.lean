module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatCompactCharts

/-!
# Reading fields on compacta
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

section
variable {K : Set ℂ}

/-- Pair an integrable field against a continuous weight on a compactum. -/
@[expose]
def reading (K : Set ℂ) (D φ : ℂ → ℝ) := ∫ z in K, D z * φ z

lemma ride (hk : IsCompact K) {d φ : ℂ → ℝ} (hd : IntegrableOn d K)
    (hf : ContinuousOn φ K) : IntegrableOn (fun z => d z * φ z) K :=
  hd.mul_continuousOn hf hk

variable {ι : Type*} {l : Filter ι}

/-- Local L¹ approximation. -/
structure Clears (K : Set ℂ) (l : Filter ι) (D : ι → ℂ → ℝ) (d : ℂ → ℝ) : Prop where
  base : IntegrableOn d K
  tail : ∀ᶠ i in l, IntegrableOn (D i) K
  tends : Tendsto (fun i => ∫ z in K, |D i z - d z|) l (𝓝 0)

variable {D : ι → ℂ → ℝ} {d : ℂ → ℝ}

lemma Clears.test_of_tendsto (h : Clears K l D d) (hk : IsCompact K)
    (φ : ι → ℂ → ℝ) (B : ℝ)
    (hc : ∀ᶠ i in l, ContinuousOn (φ i) K ∧ ∀ z ∈ K, |φ i z| ≤ B)
    {v : ℝ} (ht : Tendsto (fun i => reading K d (φ i)) l (𝓝 v)) :
    Tendsto (fun i => reading K (D i) (φ i)) l (𝓝 v) := by
  refine ht.congr_dist ?_
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Tendsto (fun i => (∫ z in K, |D i z - d z|) * B) l (𝓝 0) from
      zero_mul B ▸ h.tends.mul_const B)
  filter_upwards [h.tail,hc] with i hi hv
  unfold reading
  rw [dist_comm, Real.dist_eq, ← integral_sub (ride hk hi hv.1) (ride hk h.base hv.1),
    ← integral_mul_const]
  simp_rw [← sub_mul]
  exact (abs_integral_le_integral_abs).trans (setIntegral_mono_on
    (ride hk (hi.integrable.sub h.base) hv.1).integrable.abs
    ((hi.integrable.sub h.base).abs.mul_const B) hk.measurableSet
    (fun z hz => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv.2 z hz) (abs_nonneg _)))

lemma Clears.test (h : Clears K l D d) (hk : IsCompact K)
    {φ} (hc : ContinuousOn φ K) :
    Tendsto (fun i => reading K (D i) φ) l (𝓝 (reading K d φ)) := by
  obtain ⟨B,hB⟩ := (hk.image_of_continuousOn hc.abs).bddAbove
  exact h.test_of_tendsto hk _ B
    (.of_forall fun _ => ⟨hc,fun z hz => hB ⟨z,hz,rfl⟩⟩) tendsto_const_nhds

lemma Clears.test_param (h : Clears K l D d) (hk : IsCompact K) [l.IsCountablyGenerated]
    {A : Type*} [TopologicalSpace A] {P : Set A} (hp : IsCompact P)
    {φ : A → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry φ) (P ×ˢ K))
    {y : ι → A} {x : A} (hx : x ∈ P) (ht : Tendsto y l (𝓝[P] x)) :
    Tendsto (fun i => reading K (D i) (φ (y i))) l (𝓝 (reading K d (φ x))) := by
  obtain ⟨B,hB⟩ := ((hp.prod hk).image_of_continuousOn hc.abs).bddAbove
  have he : ∀ᶠ i in l, ContinuousOn (φ (y i)) K ∧ ∀ z ∈ K, |φ (y i) z| ≤ B :=
    (ht.eventually self_mem_nhdsWithin).mono fun i hi =>
      ⟨hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨hi,hz⟩),
        fun z hz => hB ⟨(y i,z),⟨hi,hz⟩,rfl⟩⟩
  refine h.test_of_tendsto hk _ B he ?_
  refine tendsto_integral_filter_of_dominated_convergence _
    (he.mono fun i hi => (ride hk h.base hi.1).integrable.aestronglyMeasurable) ?_
    (h.base.integrable.abs.mul_const B) ?_
  · exact he.mono fun i hi => (ae_restrict_mem hk.measurableSet).mono fun z hz => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hi.2 z hz) (abs_nonneg _)
  · exact (ae_restrict_mem hk.measurableSet).mono fun z hz =>
      (((hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hy => ⟨hy,hz⟩)) x hx).tendsto.comp ht).const_mul _

lemma Clears.mono {L} (h : Clears K l D d) (hL : L ⊆ K) : Clears L l D d where
  base := h.base.mono_set hL
  tail := h.tail.mono fun _ hi => hi.mono_set hL
  tends := squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (h.tail.mono fun _ hi => setIntegral_mono_set (hi.integrable.sub h.base).abs
      (.of_forall fun _ => abs_nonneg _) (.of_forall hL)) h.tends

lemma Clears.union {L} (h : Clears K l D d) (h' : Clears L l D d) :
    Clears (K ∪ L) l D d where
  base := h.base.union h'.base
  tail := (h.tail.and h'.tail).mono fun _ hi => hi.1.union hi.2
  tends := by
    refine squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
      (zero_add (0:ℝ) ▸ h.tends.add h'.tends :
        Tendsto (fun i => (∫ z in K, |D i z - d z|) + (∫ z in L, |D i z - d z|)) l (𝓝 0))
    filter_upwards [h.tail,h'.tail] with i hi hi'
    have g : IntegrableOn (fun z => |D i z - d z|) K := (hi.integrable.sub h.base).abs
    have g' : IntegrableOn (fun z => |D i z - d z|) L := (hi'.integrable.sub h'.base).abs
    rw [← integral_add_measure g g']
    exact integral_mono_measure (Measure.restrict_union_le K L) (.of_forall fun _ => abs_nonneg _)
      (g.integrable.add_measure g')

lemma Clears.glue (hk : IsCompact K)
    (h : ∀ z ∈ K, ∃ L ∈ 𝓝 z, Clears L l D d) :
    Clears K l D d := by
  refine hk.induction_on ?_ (fun _ _ s k => k.mono s) ?_ ?_
  · exact ⟨by simp, .of_forall (by simp), by simp [tendsto_const_nhds]⟩
  · exact fun _ _ => Clears.union
  · intro z hz
    obtain ⟨L,m,c⟩ := h z hz
    exact ⟨_,nhdsWithin_le_nhds m,c⟩

lemma Clears.comp {β : Type*} {p : Filter β} (h : Clears K l D d)
    {u : β → ι} (ht : Tendsto u p l) : Clears K p (D ∘ u) d :=
  ⟨h.base,ht.eventually h.tail,h.tends.comp ht⟩

variable {X : Type*} [MetricSpace X]

@[expose] def apart (f g : ℂ → X) (z : ℂ) := dist (f z) (g z) ^ 2

/-- Square integrable field. -/
structure TiltedLaw (K : Set ℂ) (f : ℂ → X) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict K)
  int (x : X) : IntegrableOn (apart f (fun _ => x)) K

structure Lifted (K : Set ℂ) (l : Filter ι) (F : ι → ℂ → X) (f : ℂ → X) : Prop where
  base : TiltedLaw K f
  tail : ∀ᶠ i in l, TiltedLaw K (F i)
  tends : Tendsto (fun i => ∫ z in K, apart (F i) f z) l (𝓝 0)

variable {f g k : ℂ → X} {F G : ι → ℂ → X}

lemma fog (hk : IsCompact K) (hf : ContinuousOn f K) : TiltedLaw K f :=
  ⟨hf.aestronglyMeasurable hk.measurableSet,
    fun x => (show ContinuousOn (apart f (fun _ => x)) K from
      fun _ hz => ((hf _ hz).dist continuousWithinAt_const).pow 2).integrableOn_compact hk⟩

lemma apart_int (hf : AEStronglyMeasurable f (volume.restrict K))
    (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : IntegrableOn (apart f k) K) (h' : IntegrableOn (apart g k) K) :
    IntegrableOn (apart f g) K := by
  refine ((h.integrable.add h').const_mul 2).mono' ((hf.dist hg).pow _) (.of_forall fun z => ?_)
  dsimp [apart]
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ dist_nonneg (dist_triangle_right _ _ (k z)) 2).trans
    (by nlinarith [sq_nonneg (dist (f z) (k z) - dist (g z) (k z))])

lemma TiltedLaw.pair (hf : TiltedLaw K f) (hg : TiltedLaw K g) : IntegrableOn (apart f g) K :=
  apart_int hf.meas hg.meas (hf.int (f 0)) (hg.int (f 0))

lemma TiltedLaw.close (hf : TiltedLaw K f) (hg : AEStronglyMeasurable g (volume.restrict K))
    (h : IntegrableOn (apart g f) K) : TiltedLaw K g :=
  ⟨hg,fun x => apart_int hg aestronglyMeasurable_const h ((hf.int x).integrable.congr
    (.of_forall fun z => by dsimp [apart]; rw [dist_comm]))⟩

private lemma point {ε : ℝ} (he : 0 < ε) (x y a b : X) :
    |dist x y ^ 2 - dist a b ^ 2| ≤
      ε * dist a b ^ 2 + (2 * (1 + ε⁻¹)) * (dist x a ^ 2 + dist y b ^ 2) := by
  set u := dist x y
  set v := dist a b
  set p := dist x a
  set q := dist y b
  have huv : |u - v| ≤ p + q := dist_dist_dist_le _ _ _ _
  calc
    _ ≤ (p + q) * ((p + q) + 2 * v) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (show 0 ≤ u+v from by positivity), mul_comm]
      exact mul_le_mul huv (by linarith [(abs_le.mp huv).2]) (by positivity) (by positivity)
    _ ≤ ε * v ^ 2 + (1 + ε⁻¹) * (p + q) ^ 2 := by
      field_simp
      nlinarith [sq_nonneg (ε*v - (p+q))]
    _ ≤ _ := by
      rw [mul_right_comm 2, mul_comm _ (1 + ε⁻¹)]
      gcongr
      nlinarith [sq_nonneg (p-q)]

lemma Lifted.pair (hf : Lifted K l F f) (hg : Lifted K l G g) :
    Clears K l (fun i => apart (F i) (G i)) (apart f g) where
  base := hf.base.pair hg.base
  tail := (hf.tail.and hg.tail).mono fun _ h => h.1.pair h.2
  tends := tendsto_order.2
    ⟨fun _ ha => .of_forall fun _ =>
      ha.trans_le (integral_nonneg (fun _ => abs_nonneg _)), fun ε he => by
      let M := ∫ z in K, apart f g z
      obtain ⟨r,hr,hre⟩ : ∃ r : ℝ, 0 < r ∧ r * M < ε :=
        ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
          (((continuous_id'.mul continuous_const).continuousAt (x := 0)).tendsto.mono_left
            nhdsWithin_le_nhds |>.eventually (gt_mem_nhds (by simpa using he)))).exists
      have t := ((hf.tends.add hg.tends).const_mul (2 * (1+r⁻¹))).const_add (r * M)
      filter_upwards [hf.tail, hg.tail,
        t.eventually (gt_mem_nhds (by simpa using hre))] with i hi hj hε
      apply lt_of_le_of_lt _ hε
      have p := (hi.pair hf.base).integrable
      have q := (hj.pair hg.base).integrable
      have m := (hf.base.pair hg.base).integrable
      dsimp only [M]
      rw [← integral_add p q, ← integral_const_mul, ← integral_const_mul]
      have s : IntegrableOn (fun z => apart (F i) f z + apart (G i) g z) K := p.add q
      rw [← integral_add (m.const_mul _) (s.integrable.const_mul _)]
      exact integral_mono (((hi.pair hj).integrable.sub m).abs)
        ((m.const_mul _).add ((p.add q).const_mul _)) (fun _ => point hr _ _ _ _)⟩

lemma TiltedLaw.self (hf : TiltedLaw K f) (l : Filter ι) : Lifted K l (fun _ => f) f :=
  ⟨hf,.of_forall fun _ => hf,by simp [apart, tendsto_const_nhds]⟩

variable {Y : Type*} [MetricSpace Y]

lemma apart_comp (b : X ≃ᵢ Y) (f g : ℂ → X) :
    apart (b ∘ f) (b ∘ g) = apart f g :=
  funext fun _ => congrArg (· ^ 2) (b.dist_eq _ _)

lemma TiltedLaw.post (hf : TiltedLaw K f) (b : X ≃ᵢ Y) : TiltedLaw K (b ∘ f) where
  meas := b.continuous.comp_aestronglyMeasurable hf.meas
  int x := by
    obtain ⟨y,rfl⟩ := b.surjective x
    exact (apart_comp b f (fun _ => y)).symm ▸ hf.int y

lemma Lifted.post (hf : Lifted K l F f) (b : X ≃ᵢ Y) :
    Lifted K l (fun i => b ∘ F i) (b ∘ f) where
  base := hf.base.post b
  tail := hf.tail.mono fun _ h => h.post b
  tends := by simp_rw [apart_comp]; exact hf.tends

end
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
