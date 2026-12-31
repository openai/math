module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps

/-!
# Large masses and triangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

section Blowup

variable {ι : Type*} {X : Type} [MeasurableSpace X]
variable {μ : ι → Measure X} {K S : Set X}

/-- Uniformly bounded mass. -/
def MassBound (μ : ι → Measure X) (K : Set X) : Prop :=
  ∃ a : ℝ≥0∞, a < ∞ ∧ ∀ i, μ i K ≤ a

lemma MassBound.empty (μ : ι → Measure X) : MassBound μ ∅ :=
  ⟨0,by simp,fun _ => by simp⟩

lemma MassBound.subset (h : MassBound μ K) (s : S ⊆ K) : MassBound μ S :=
  let ⟨a,b,c⟩ := h; ⟨a,b,fun i => (measure_mono s).trans (c i)⟩

lemma MassBound.union (h : MassBound μ K) (g : MassBound μ S) : MassBound μ (K ∪ S) :=
  let ⟨a,b,c⟩ := h
  let ⟨d,e,f⟩ := g
  ⟨a+d,ENNReal.add_lt_top.mpr ⟨b,e⟩,fun i =>
    (measure_union_le ..).trans (add_le_add (c i) (f i))⟩

variable [TopologicalSpace X] {x : X}

/-- Arbitrarily large mass in each neighborhood. -/
def Explodes (μ : ι → Measure X) (x : X) : Prop :=
  ∀ ⦃K : Set X⦄, K ∈ 𝓝 x → ¬ MassBound μ K

lemma Explodes.exists_gt (e : Explodes μ x) (k : K ∈ 𝓝 x) {a : ℝ≥0∞} (h : a < ∞) :
    ∃ i, a < μ i K := by
  by_contra! g; exact e k ⟨a,h,g⟩

lemma Explodes.exists_mul (e : Explodes μ x) (k : K ∈ 𝓝 x) {a : ℝ≥0∞} (h : a < ∞)
    {c : ℝ} (hc : 0 < c) : ∃ i, a < ENNReal.ofReal c * μ i K := by
  have z := (ENNReal.ofReal_pos.mpr hc).ne'
  obtain ⟨i,hi⟩ := e.exists_gt k (ENNReal.div_lt_top h.ne z)
  rw [ENNReal.div_lt_iff (.inl z) (.inr h.ne), mul_comm] at hi
  exact ⟨i,hi⟩

lemma massBound (c : IsCompact K) (h : ∀ x ∈ K, ¬ Explodes μ x) : MassBound μ K := by
  refine c.induction_on (MassBound.empty μ) (fun _ _ s g => g.subset s)
    (fun _ _ => MassBound.union) ?_
  intro x hx
  specialize h x hx
  unfold Explodes at h
  push Not at h
  obtain ⟨s,n,b⟩ := h
  exact ⟨s,mem_nhdsWithin_of_mem_nhds n,b⟩

end Blowup

variable {ι : Type*} {U V W K : Set D}

/-- Triangle when the second edge explodes at `l`. -/
lemma Explodes.mul {μ ν ρ : ι → Measure D} {l : D}
    (e : Explodes ν l) (h : ∀ i, MassTriangle U V W (μ i) (ν i) (ρ i))
    (hl : V ∈ 𝓝 l)
    (k : IsCompact K) (ku : K ⊆ U)
    {S : Set D} (hs : IsOpen S) (sw : S ⊆ W) (ks : K * {l} ⊆ S)
    {a : ℝ≥0∞} (low : ∀ i, a ≤ μ i K)
    {m : Measure D} (fin : LocFin S m)
    (high : ∀ i T, IsCompact T → T ⊆ S → ρ i T ≤ m T) :
    a ≤ m (K * {l}) := by
  by_contra! bad
  obtain ⟨O,ko,o,os,small⟩ := fin.open_approx hs (k.mul isCompact_singleton) ks bad
  obtain ⟨A,B,_,b,ka,lb,sub⟩ := generalized_tube_lemma k
    (isCompact_singleton (x := l)) (o.preimage continuous_mul)
    (fun ⟨_,_⟩ hx => ko (mul_mem_mul hx.1 hx.2))
  obtain ⟨J,j,lj,s⟩ := exists_compact_subset (b.inter isOpen_interior)
    (mem_inter (lb (mem_singleton l)) (mem_interior_iff_mem_nhds.mpr hl))
  have jv := s.trans (inter_subset_right.trans interior_subset)
  have prod : K * J ⊆ O := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact sub (mk_mem_prod (ka hx) (s hy).1)
  obtain ⟨c,hc,hc'⟩ := k.exists_forall_le' continuous_scale.continuousOn
    (fun x _ => scale_pos x)
  obtain ⟨i,large⟩ := e.exists_mul (mem_interior_iff_mem_nhds.mp lj)
    (small.trans_le le_top) hc
  have le := h i k ku j jv (prod.trans (os.trans sw)) c hc'
  exact (lt_min (small.trans_le (low i)) large).not_ge
    (le.trans ((high i _ (k.mul j) (prod.trans os)).trans (measure_mono prod)))

lemma LocFin.integral_lower_mul {μ : Measure D} (h : LocFin U μ)
    {f : D → ℝ} (hf : NTest U f) (k : MeasurableSet K) {c : ℝ}
    (hc : ∀ x ∈ K, c ≤ f x) :
    ENNReal.ofReal c * μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
  classical
  rw [ofReal_integral_eq_lintegral_ofReal (h.integrable hf.toTestOn) (.of_forall hf.nonneg)]
  calc
    _ = ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal c) x ∂μ := by simp [lintegral_indicator k]
    _ ≤ _ := lintegral_mono fun x => by
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]; exact ENNReal.ofReal_le_ofReal (hc x hx)
      · simp [hx]

/-- Comparing masses via transformation of tests. -/
lemma transform_lower {μ ν : Measure D} (m : LocFin U μ) (n : LocFin V ν)
    (v : IsOpen V)
    {p : D → D} {w : D → ℝ}
    (test : ∀ f : D → ℝ, NTest V f →
      NTest U (fun x => w x * f (p x)) ∧
      (∫ x, w x * f (p x) ∂μ) ≤ ∫ x, f x ∂ν)
    (k : MeasurableSet K)
    {J : Set D} (j : IsCompact J) (sub : J ⊆ V) (pk : MapsTo p K J)
    {c : ℝ} (low : ∀ x ∈ K, c ≤ w x) :
    ENNReal.ofReal c * μ K ≤ ν J := by
  by_contra! h
  obtain ⟨O,jo,o,s,b⟩ := n.open_approx v j sub h
  obtain ⟨f,hf,hb,one⟩ := NTest.cutoff o j jo
  obtain ⟨hf',le⟩ := test f (hf.mono s)
  apply b.not_ge
  exact (m.integral_lower_mul hf' k (fun x hx => by
    rw [one _ (pk hx), mul_one]; exact low x hx)).trans
      ((ENNReal.ofReal_le_ofReal le).trans (hf.integral_upper o.measurableSet hb ν))

lemma Edges.Good.reverse_lower {I : Type} {z : I → ℝ} {X : Edges D I}
    (h : X.Good z) {x y : I} (ne : x ≠ y) (u) (k : IsCompact K)
    (sub : K ⊆ allowed (z x) (z y))
    {c : ℝ} (low : ∀ d ∈ K, c ≤ scale d⁻¹) :
    ENNReal.ofReal c * X.S x y u K ≤ X.S y x u K⁻¹ := by
  refine transform_lower (h.local_edge ne u).loc (h.local_edge ne.symm u).loc
    (isOpen_allowed ..) (p := Inv.inv) (w := fun d => scale d⁻¹)
    (fun f hf => ⟨hf.checkTest,(h.check_score ne.symm hf u).le⟩)
    k.measurableSet k.inv ?_ (fun d hd => by simpa) low
  rw [← inv_allowed]
  exact preimage_mono sub

lemma Explodes.inv {μ ν : ι → Measure D} {l : D}
    (e : Explodes μ l) (hu : U ∈ 𝓝 l)
    (h : ∀ i K, IsCompact K → K ⊆ U → ∀ c, (∀ d ∈ K, c ≤ scale d⁻¹) →
      ENNReal.ofReal c * μ i K ≤ ν i K⁻¹) :
    Explodes ν l⁻¹ := by
  rintro J lj ⟨a,ha,b⟩
  have lj' : J⁻¹ ∈ 𝓝 l := (continuous_inv.tendsto l) lj
  obtain ⟨K,k,lk,s⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hu lj'))
  obtain ⟨c,hc,hc'⟩ := k.exists_forall_le' (continuous_scale.comp continuous_inv).continuousOn
    (fun d _ => scale_pos d⁻¹)
  obtain ⟨i,big⟩ := e.exists_mul (mem_interior_iff_mem_nhds.mp lk) ha hc
  have sub := s.trans interior_subset
  exact big.not_ge ((h i K k (sub.trans inter_subset_left) c hc').trans
    ((measure_mono (show K⁻¹ ⊆ J by
      simpa using Set.inv_subset_inv.mpr (sub.trans inter_subset_right))).trans (b i)))

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
