module

public import OAI.Yamabe.Manifolds.ExtensionDomains
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery

namespace OAI

/-!
# Parametric jets

Calculus with Taylor series on a subset of a normed space, depending
continuously on parameters.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Manifolds
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

structure ParametricJet (n : ℕ∞) (f : P → E → F) (J : P → E → FormalMultilinearSeries ℝ E F)
    (u : Set P) (s : Set E) : Prop where
  order_zero : ∀ p ∈ u, ∀ x ∈ s, (J p x 0).curry0 = f p x
  hasFDerivWithinAt : ∀ p ∈ u, ∀ k : ℕ, (k : ℕ∞) < n → ∀ x ∈ s,
    HasFDerivWithinAt (fun y => J p y k) (J p x k.succ).curryLeft s x
  continuousOn_coefficients : ∀ k : ℕ, (k : ℕ∞) ≤ n → ContinuousOn (fun z : P × E => J z.1 z.2 k) (u ×ˢ s)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ∞} {f g : P → E → F} {J K : P → E → FormalMultilinearSeries ℝ E F}
  {u : Set P} {s t : Set E} {k : ℕ}

namespace ParametricJet

theorem taylor (h : ParametricJet n f J u s) (p : P) (hp : p ∈ u) :
    HasFTaylorSeriesUpToOn n (f p) (J p) s where
  zero_eq := h.order_zero p hp
  fderivWithin k hk := h.hasFDerivWithinAt p hp k (by exact_mod_cast hk)
  cont k hk := (h.continuousOn_coefficients k (by exact_mod_cast hk)).comp
    (continuousOn_const (c := p) |>.prodMk continuousOn_id) (fun _ hx => ⟨hp, hx⟩)

theorem mk' (hf : ∀ p ∈ u, HasFTaylorSeriesUpToOn n (f p) (J p) s)
    (hc : ∀ k : ℕ, (k : ℕ∞) ≤ n → ContinuousOn (fun z : P × E => J z.1 z.2 k) (u ×ˢ s)) :
    ParametricJet n f J u s where
  order_zero p hp := (hf p hp).zero_eq
  hasFDerivWithinAt p hp k hk := (hf p hp).fderivWithin k (by exact_mod_cast hk)
  continuousOn_coefficients := hc

theorem continuousOn (h : ParametricJet n f J u s) :
    ContinuousOn (Function.uncurry f) (u ×ˢ s) :=
  ((continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn
    (h.continuousOn_coefficients 0 (by simp))).congr fun _ hz => (h.order_zero _ hz.1 _ hz.2).symm

theorem eq_iterated (h : ParametricJet n f J u s) (hs : UniqueDiffOn ℝ s)
    {p} (hp : p ∈ u) {x} (hx : x ∈ s) (hk : (k : ℕ∞) ≤ n) :
    J p x k = iteratedFDerivWithin ℝ k (f p) s x :=
  (h.taylor p hp).eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hs hx

theorem parametric (h : ParametricJet n f J u s) (hs : UniqueDiffOn ℝ s) : ParametricOn n f u s :=
  ⟨fun p hp => (h.taylor p hp).contDiffOn, fun k hk =>
    (h.continuousOn_coefficients k hk).congr fun _ hz => (h.eq_iterated hs hz.1 hz.2 hk).symm⟩

end ParametricJet

def taylorJetWithin (f : P → E → F) (s : Set E) (p : P) := ftaylorSeriesWithin ℝ (f p) s

theorem ParametricOn.jet (hf : ParametricOn n f u s) (hs : UniqueDiffOn ℝ s) :
    ParametricJet n f (taylorJetWithin f s) u s :=
  .mk' (fun p hp => (hf.1 p hp).ftaylorSeriesWithin hs) hf.2

namespace ParametricJet

theorem mono (h : ParametricJet n f J u s) (ht : t ⊆ s) : ParametricJet n f J u t :=
  mk' (fun p hp => (h.taylor p hp).mono ht) fun k hk =>
    (h.continuousOn_coefficients k hk).mono (prod_mono Subset.rfl ht)

theorem congr (h : ParametricJet n f J u s)
    (hf : ∀ p ∈ u, EqOn (g p) (f p) s)
    (hK : ∀ p ∈ u, ∀ x ∈ s, ∀ k : ℕ, (k : ℕ∞) ≤ n → K p x k = J p x k) :
    ParametricJet n g K u s := by
  apply mk'
  · intro p hp
    exact ((h.taylor p hp).congr (fun _ hx => hf p hp hx)).congr_series
      (fun k hk x hx => (hK p hp x hx k (by exact_mod_cast hk)).symm)
  · exact fun k hk => (h.continuousOn_coefficients k hk).congr (fun _ hz => hK _ hz.1 _ hz.2 k hk)

theorem of_local (h : ∀ x ∈ s, ∃ t ∈ 𝓝[s] x, ParametricJet n f J u t) :
    ParametricJet n f J u s where
  order_zero p hp x hx := by
    obtain ⟨t, ht, hj⟩ := h x hx
    exact hj.order_zero p hp x (mem_of_mem_nhdsWithin hx ht)
  hasFDerivWithinAt p hp k hk x hx := by
    obtain ⟨t, ht, hj⟩ := h x hx
    exact (hj.hasFDerivWithinAt p hp k hk x (mem_of_mem_nhdsWithin hx ht)).mono_of_mem_nhdsWithin ht
  continuousOn_coefficients k hk := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    obtain ⟨t, ht, hj⟩ := h x hx
    apply (hj.continuousOn_coefficients k hk (p,x) ⟨hp, mem_of_mem_nhdsWithin hx ht⟩).mono_of_mem_nhdsWithin
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin ht

theorem glue {a b : Set E} (ha : IsClosed a) (hb : IsClosed b) (hsub : s ⊆ a ∪ b)
    (h : ParametricJet n f J u (s ∩ a)) (h' : ParametricJet n f J u (s ∩ b)) :
    ParametricJet n f J u s := by
  have split (x) (hx : x ∈ s) :
      ∃ c d : Set E, x ∈ c ∧ x ∈ d ∧ c ∪ d ∈ 𝓝[s] x ∧
        ParametricJet n f J u c ∧ ParametricJet n f J u d := by
    by_cases hxa : x ∈ a
    · by_cases hxb : x ∈ b
      · refine ⟨s ∩ a, s ∩ b, ⟨hx, hxa⟩, ⟨hx, hxb⟩, ?_, h, h'⟩
        rw [← inter_union_distrib_left, inter_eq_self_of_subset_left hsub]
        exact self_mem_nhdsWithin
      · refine ⟨s ∩ a, s ∩ a, ⟨hx, hxa⟩, ⟨hx, hxa⟩, ?_, h, h⟩
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hb.isOpen_compl.mem_nhds hxb)] with y hy hyb
        exact .inl ⟨hy, (hsub hy).resolve_right hyb⟩
    · have hxb := (hsub hx).resolve_left hxa
      refine ⟨s ∩ b, s ∩ b, ⟨hx, hxb⟩, ⟨hx, hxb⟩, ?_, h', h'⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (ha.isOpen_compl.mem_nhds hxa)] with y hy hya
      exact .inl ⟨hy, (hsub hy).resolve_left hya⟩
  constructor
  · intro p hp x hx
    obtain ⟨_, _, hxc, _, _, hc, _⟩ := split x hx
    exact hc.order_zero p hp x hxc
  · intro p hp k hk x hx
    obtain ⟨_, _, hxc, hxd, hu, hc, hd⟩ := split x hx
    exact ((hc.hasFDerivWithinAt p hp k hk x hxc).union (hd.hasFDerivWithinAt p hp k hk x hxd)).mono_of_mem_nhdsWithin hu
  · rintro k hk ⟨p,x⟩ ⟨hp,hx⟩
    obtain ⟨_, _, hxc, hxd, hu, hc, hd⟩ := split x hx
    apply ((hc.continuousOn_coefficients k hk (p,x) ⟨hp,hxc⟩).union
      (hd.continuousOn_coefficients k hk (p,x) ⟨hp,hxd⟩)).mono_of_mem_nhdsWithin
    rw [nhdsWithin_prod_eq, ← prod_union]
    exact prod_mem_prod self_mem_nhdsWithin hu

protected theorem zero : ParametricJet n (fun _ _ => (0 : F)) (fun _ (_ : E) _ => 0) u s where
  order_zero _ _ _ _ := rfl
  hasFDerivWithinAt _ _ _ _ _ _ := hasFDerivWithinAt_const _ _ _
  continuousOn_coefficients _ _ := continuousOn_const

theorem const_smul (h : ParametricJet n f J u s) (a : ℝ) :
    ParametricJet n (fun p x => a • f p x) (fun p x k => a • J p x k) u s where
  order_zero p hp x hx := congrArg (a • ·) (h.order_zero p hp x hx)
  hasFDerivWithinAt p hp k hk x hx := (h.hasFDerivWithinAt p hp k hk x hx).const_smul a
  continuousOn_coefficients k hk := (continuousOn_const (c := a)).smul (h.continuousOn_coefficients k hk)

theorem pre_affine (h : ParametricJet n f J u s) (A : G →ᴬ[ℝ] E) {v : Set G} (hv : MapsTo A v s) :
    ParametricJet n (fun p x => f p (A x))
      (fun p x k => (J p (A x) k).compContinuousLinearMap fun _ => A.contLinear) u v := by
  refine mk' (fun p hp => ((h.taylor p hp).comp_continuousAffineMap A).mono hv) ?_
  intro k hk
  exact (isBoundedLinearMap_continuousMultilinearMap_comp_linear
    A.contLinear).continuous.comp_continuousOn <|
    (h.continuousOn_coefficients k hk).comp
      (continuous_fst.prodMk (A.continuous.comp continuous_snd)).continuousOn
      (fun _ hz => ⟨hz.1, hv hz.2⟩)

theorem prodMk (h : ParametricJet n f J u s)
    {g : P → E → G} {L : P → E → FormalMultilinearSeries ℝ E G}
    (hg : ParametricJet n g L u s) :
    ParametricJet n (fun p x => (f p x, g p x)) (fun p x k => (J p x k).prod (L p x k)) u s :=
  mk' (fun p hp => (h.taylor p hp).prodMk (hg.taylor p hp)) fun k hk =>
    (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G).continuous.comp_continuousOn
      ((h.continuousOn_coefficients k hk).prodMk (hg.continuousOn_coefficients k hk))

/-- Faa di Bruno, with its continuity argument applied jointly. -/
theorem comp {g : P → F → G} {L : P → F → FormalMultilinearSeries ℝ F G}
    {v : Set F} (hg : ParametricJet n g L u v) (h : ParametricJet n f J u s)
    (hv : ∀ p ∈ u, MapsTo (f p) s v) :
    ParametricJet n (fun p x => g p (f p x)) (fun p x => (L p (f p x)).taylorComp (J p x)) u s := by
  refine mk' (fun p hp => (hg.taylor p hp).comp (h.taylor p hp) (hv p hp)) ?_
  intro k hk
  apply continuousOn_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have h₁ := (hg.continuousOn_coefficients c.length ((Nat.cast_le.mpr c.length_le).trans hk)).comp
    (continuous_fst.continuousOn.prodMk h.continuousOn) (fun _ hz => ⟨hz.1, hv _ hz.1 hz.2⟩)
  have h₂ : ContinuousOn (fun z : P × E => fun i => J z.1 z.2 (c.partSize i)) (u ×ˢ s) :=
    continuousOn_pi.mpr fun i => h.continuousOn_coefficients _ ((Nat.cast_le.mpr (c.partSize_le i)).trans hk)
  exact B.continuous_uncurry_of_multilinear.comp_continuousOn (h₁.prodMk h₂)

theorem of_contDiffOn {φ : E → F} (h : ContDiffOn ℝ n φ s) (hs : UniqueDiffOn ℝ s) :
    ParametricJet n (fun _ => φ) (taylorJetWithin (fun _ => φ) s) u s :=
  mk' (fun _ _ => h.ftaylorSeriesWithin hs) fun k hk =>
    ((h.ftaylorSeriesWithin hs).cont k (by exact_mod_cast hk)).comp
      continuous_snd.continuousOn (fun _ hz => hz.2)

end ParametricJet

end Yamabe.Manifolds
end
end

/-!
# Summing jets on convex domains

With summable local bounds on each jet component, use dominated convergence
for the first-order errors. We assume pointwise series convergence rather than
completeness of the range.
-/

noncomputable section

namespace Yamabe.Manifolds
open Set Filter Topology

variable {E F P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P]

namespace Seeley

variable {ι : Type*}

omit [TopologicalSpace P] in
lemma dominated {e : P → ι → F} {a : P → F} {b : ι → ℝ} {w : P → ℝ} {l : Filter P}
    (hw : ∀ x, 0 ≤ w x)
    (he : ∀ᶠ x in l, HasSum (e x) (a x))
    (hb : Summable b) (hbd : ∀ᶠ x in l, ∀ i, w x * ‖e x i‖ ≤ b i)
    (ht : ∀ i, Tendsto (fun x => w x * ‖e x i‖) l (𝓝 0)) :
    Tendsto (fun x => w x * ‖a x‖) l (𝓝 0) := by
  have hb' : ∀ᶠ x in l, ∀ i, ‖w x * ‖e x i‖‖ ≤ b i := by
    filter_upwards [hbd] with x hx i
    rw [Real.norm_of_nonneg (mul_nonneg (hw x) (norm_nonneg _))]
    exact hx i
  have h := tendsto_tsum_of_dominated_convergence (f := fun x i => w x * ‖e x i‖)
    (g := fun _ => 0) hb ht hb'
  rw [tsum_zero] at h
  refine squeeze_zero' (.of_forall fun x => mul_nonneg (hw x) (norm_nonneg _)) ?_ h
  filter_upwards [he, hb'] with x hx hb''
  rw [← norm_smul_of_nonneg (hw x)]
  exact (hx.const_smul (w x)).norm_le_of_bounded (hb.of_norm_bounded hb'').hasSum
    (fun i => (norm_smul_of_nonneg (hw x) _).le)

lemma continuous_sum {s : Set P} {f : ι → P → F} {g : P → F}
    (hc : ∀ i, ContinuousOn (f i) s)
    (hs : ∀ x ∈ s, HasSum (fun i => f i x) (g x))
    (hbd : ∀ x ∈ s, ∃ b : ι → ℝ, Summable b ∧ ∀ᶠ y in 𝓝[s] x, ∀ i, ‖f i y‖ ≤ b i) :
    ContinuousOn g s := by
  intro x hx
  obtain ⟨b, hb, hb'⟩ := hbd x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  suffices Tendsto (fun y => 1 * ‖g y - g x‖) (𝓝[s] x) (𝓝 0) by simpa
  refine dominated (e := fun y i => f i y - f i x) (fun _ => zero_le_one) ?_ (hb.add hb) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy using (hs y hy).sub (hs x hx)
  · filter_upwards [hb'] with y hy i
    rw [one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hy i) (hb'.self_of_nhdsWithin hx i))
  · intro i
    simpa only [one_mul] using tendsto_iff_norm_sub_tendsto_zero.mp (hc i x hx)

lemma deriv_sum {s : Set E} {x : E} {f : ι → E → F} {g : E → F}
    {D : ι → E → E →L[ℝ] F} {G : E →L[ℝ] F}
    (hc : ∀ i, ∀ y ∈ s, HasFDerivWithinAt (f i) (D i y) s y)
    (hs : ∀ y ∈ s, HasSum (fun i => f i y) (g y))
    (hD : HasSum (fun i => D i x) G)
    (hx : x ∈ s) (hconv : Convex ℝ s)
    (hbd : ∃ b : ι → ℝ, Summable b ∧ ∀ᶠ y in 𝓝[s] x, ∀ i, ‖D i y‖ ≤ b i) :
    HasFDerivWithinAt g G s x := by
  obtain ⟨b, hb, hb'⟩ := hbd
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.mp hb'
  rw [hasFDerivWithinAt_iff_tendsto]
  refine dominated (e := fun y i => f i y - f i x - D i x (y-x))
    (fun _ => by positivity) ?_ (hb.add hb) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ((hs y hy).sub (hs x hx)).sub
      ((ContinuousLinearMap.apply ℝ F (y-x)).hasSum hD)
  · have hx' : x ∈ Metric.ball x r ∩ s := ⟨Metric.mem_ball_self hr, hx⟩
    filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hr)] with y hy i
    have hxb := hr' hx' i
    by_cases h : y = x
    · have hb0 := (norm_nonneg _).trans hxb
      simpa [h] using add_nonneg hb0 hb0
    · rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)), mul_comm, add_mul]
      apply (norm_sub_le _ _).trans
      apply add_le_add
      · exact ((convex_ball x r).inter hconv).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz => (hc i z hz.2).mono inter_subset_right)
          (fun _ hz => hr' hz i) hx' ⟨hy.2, hy.1⟩
      · exact ((D i x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hxb (norm_nonneg _))
  · exact fun i => hasFDerivWithinAt_iff_tendsto.mp (hc i x hx)

end Seeley

/-- Summing a locally normally convergent family of jets. -/
public theorem ParametricJet.tsum {ι : Type*} {n : ℕ∞} {u : Set P} {s : Set E}
    {f : ι → P → E → F} {J : ι → P → E → FormalMultilinearSeries ℝ E F}
    (hf : ∀ i, ParametricJet n (f i) (J i) u s)
    (hc : Convex ℝ s)
    (hs : ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ p ∈ u, ∀ x ∈ s, Summable fun i => J i p x k)
    (hb : ∀ k : ℕ, (k : ℕ∞) ≤ n → ∀ z ∈ u ×ˢ s, ∃ b : ι → ℝ, Summable b ∧
      ∀ᶠ w in 𝓝[u ×ˢ s] z, ∀ i, ‖J i w.1 w.2 k‖ ≤ b i) :
    ParametricJet n (fun p x => ∑' i, f i p x) (fun p x k => ∑' i, J i p x k) u s where
  order_zero p hp x hx := by
    refine HasSum.tsum_eq ?_ |>.symm
    have eq : (fun i => f i p x) = fun i => (J i p x 0).curry0 :=
      funext fun i => ((hf i).order_zero p hp x hx).symm
    rw [eq]
    exact (hs 0 (by simp) p hp x hx).hasSum.map (continuousMultilinearCurryFin0 ℝ E F)
      (continuousMultilinearCurryFin0 ℝ E F).continuous
  continuousOn_coefficients k hk := Seeley.continuous_sum (fun i => (hf i).continuousOn_coefficients k hk)
    (fun _ hz => (hs k hk _ hz.1 _ hz.2).hasSum) (hb k hk)
  hasFDerivWithinAt p hp k hk x hx := by
    have hk' : (k.succ : ℕ∞) ≤ n := by
      rw [Nat.cast_succ, ENat.add_one_le_iff (by simp)]
      exact hk
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin k.succ => E) F
    refine Seeley.deriv_sum (fun i => (hf i).hasFDerivWithinAt p hp k hk)
      (fun y hy => (hs k hk.le p hp y hy).hasSum) ?_ hx hc ?_
    · exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasSum (hs k.succ hk' p hp x hx).hasSum
    · obtain ⟨b, hs', he⟩ := hb k.succ hk' (p,x) ⟨hp,hx⟩
      have ht : Tendsto (fun y => (p,y)) (𝓝[s] x) (𝓝[u ×ˢ s] (p,x)) :=
        (continuousWithinAt_const.prodMk continuousWithinAt_id).tendsto_nhdsWithin
          (fun _ hy => ⟨hp,hy⟩)
      refine ⟨b, hs', ?_⟩
      filter_upwards [ht.eventually he] with y hy i
      exact (L.norm_map _).le.trans (hy i)

end Yamabe.Manifolds
end

end OAI
