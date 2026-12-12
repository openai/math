module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.MeshTracking
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamChange

/-!
# Gluing estimate via a wide tent

Use tracking on the comparison and scalar estimates, to reduce to a bounded
neighborhood of the switched seams; close by the bounded number of faces
here. In particular this approach doesn't call for layer-by-layer insertion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

def lacing {ι : Type} (M N : Mesh ι) := {e | M.twin e ≠ N.twin e}

class Stitching : Prop where
  off {ι : Type} [Finite ι]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {M N : Mesh ι} {p : ι → ℂ → S} {q : ι → ℂ → T} {g : Cloth ι}
    (hp : M.Realizes g p) (hq : N.Realizes g q) (neg : M.neg = N.neg) :
    ∃ e, Crossing (seam p (lacing M N))ᶜ e p q ∧
      ∀ x ∈ (seam p (lacing M N))ᶜ, HolAt e x

section

private theorem support_bound {ι : Type} [Finite ι] {M : Mesh ι}
    {S : Type} [MetricSpace S] {p : ι → ℂ → S} {n : ℕ} {R : ℝ}
    (hp : M.Presents p) (hn : M.Bounded n)
    {s : Set (Edge ι)} (hs : s.ncard ≤ n)
    {b : ι → ℝ} (hb : ∀ i, b i ≤ 1) (c : Edge ι → S)
    (h : ∀ i, b i ≠ 0 → ∃ e ∈ s, ∃ w ∈ patch, tread p (R+1) (c e) (p i w) ≤ R) :
    (∑' i, b i) ≤ ↑(n * (3*n)^(⌈8*R⌉₊+1)) := by
  classical
  let V (e : s) := {i | ∃ w ∈ patch, tread p (R+1) (c e) (p i w) ≤ R}
  have vu := Mesh.ncard_union_bound V (fun e => hp.ncard_faces hn (lt_add_one R) (c e))
  rw [Nat.card_coe_set_eq] at vu
  have vb := vu.trans (Nat.mul_le_mul_right _ hs)
  rw [← Nat.card_coe_set_eq] at vb
  have sub : Function.support b ⊆ ⋃ e, V e := fun i hi => by
    obtain ⟨e,he,h⟩ := h i hi
    exact mem_iUnion.mpr ⟨⟨e,he⟩,h⟩
  let := Fintype.ofFinite (⋃ e, V e)
  rw [← tsum_subtype_eq_of_support_subset sub, tsum_fintype]
  refine (Finset.sum_le_card_nsmul Finset.univ (fun i : (⋃ e, V e) => b i) 1 (fun i _ => hb i)).trans ?_
  rw [nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact_mod_cast vb

private theorem tent (n : ℕ) {δ : ℝ≥0} (hd : 0 < (δ:ℝ)) :
    ∃ (A R : ℝ), 0 < A ∧ 0 < R ∧ ∀ {ι : Type} [Finite ι]
      {S : Type} [TopologicalSpace S] [T2Space S]
      {M : Mesh ι} {p : ι → ℂ → S} {s : Set (Edge ι)} {z : ι → ℂ},
      M.Presents p → M.Bounded n → s.ncard ≤ n → (∀ i, z i ∈ patch) →
      ∃ σ : ι → ℂ → ℝ,
        M.Fits σ ∧ FaceLip δ σ ∧
        (∀ i w, w ∈ patch → p i w ∈ seam p s → 1 ≤ σ i w) ∧
        (∀ i, 0 ≤ σ i (z i)) ∧
        (∑' i, σ i (z i)) ≤ A ∧
        (∀ i, σ i (z i) ≠ 0 → ∃ e ∈ s,
          tread p (R+1) (p e.1 (edge e.2 (1/2))) (p i (z i)) ≤ R) := by
  let R := 2 + 1/(δ:ℝ)
  have Rp : 0 < R := by unfold R; positivity
  refine ⟨↑(n * (3*n)^(⌈8*R⌉₊+1)) + 1, R, by positivity, Rp, ?_⟩
  intro ι _ S _ _ M p s z hp hn hs hz
  by_cases h : (seam p s).Nonempty
  swap
  · exact ⟨fun _ _ => 0, hp.fits_comp (fun _ => 0), fun _ =>
      ((LipschitzWith.const _).weaken zero_le).lipschitzOnWith,
      fun _ _ _ hi => (h ⟨_,hi⟩).elim, fun _ => le_rfl,
      by rw [tsum_zero]; positivity, fun _ hi => (hi rfl).elim⟩
  let := hp.metric (show 0 < R+1 by positivity)
  let t (x : S) := max 0 (1 - δ * infDist x (seam p s))
  have lip : LipschitzWith δ t := by
    refine LipschitzWith.const_max (LipschitzWith.of_dist_le_mul fun x y => ?_) _
    rw [dist_sub_left, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hd]
    apply mul_le_mul_of_nonneg_left _ hd.le
    simpa [Real.dist_eq] using (lipschitz_infDist_pt (seam p s)).dist_le_mul x y
  have one x : t x ≤ 1 := max_le zero_le_one (sub_le_self 1 (mul_nonneg hd.le infDist_nonneg))
  let c (e : Edge ι) := p e.1 (edge e.2 (1/2))
  have reach i (hi : t (p i (z i)) ≠ 0) : ∃ e ∈ s, dist (c e) (p i (z i)) ≤ R := by
    have hd' : δ * infDist (p i (z i)) (seam p s) < 1 :=
      not_le.mp fun hh => hi (max_eq_left (sub_nonpos.mpr hh))
    obtain ⟨_,⟨e,he,a,ha,rfl⟩,d⟩ := (infDist_lt_iff h).mp ((lt_div_iff₀' hd).mpr hd')
    rw [dist_comm] at d
    have hm := edge_mem e.2 (by show (1/2 : ℝ) ∈ Icc 0 1; constructor <;> norm_num)
    have he' : dist (c e) (p e.1 (edge e.2 a)) ≤ 2 :=
      (tread_step p (R+1) e.1 hm (edge_mem _ ha)).trans (dist_le_two hm (edge_mem _ ha))
    exact ⟨e,he,(dist_triangle ..).trans (add_le_add he' d.le)⟩
  refine ⟨fun i => t ∘ p i,hp.fits_comp t,fun i => ?_,fun i w _ hi => ?_,
    fun _ => le_max_left .., ?_,reach⟩
  · simpa using lip.comp_lipschitzOnWith
      (faceLip_one (show dist = tread p (R+1) from rfl) i)
  · simp [t, infDist_zero_of_mem hi]
  · refine (support_bound hp hn hs (fun i => one (p i (z i))) c (R := R) ?_).trans
      (le_add_of_nonneg_right zero_le_one)
    intro i hi
    obtain ⟨e,he,hd⟩ := reach i hi
    exact ⟨e,he,_,hz i,hd⟩

end

theorem Gluing.of_prerequisites [Charge.{u}] [Fresh] [FluxComparison.{u}]
    [Barrier.{u}] [Tracking.{u}] [Tracking.{0}] [Stitching] : Gluing.{u} where
  estimate n := by
    intro K w ρ hK hw hρ
    obtain ⟨D,hD,tr⟩ := Tracking.bound.{u} n hK hw hρ
    obtain ⟨B,hB,ts⟩ := Tracking.bound.{0} n hK hw hρ
    obtain ⟨d,hd,dB⟩ := exists_between (show 0 < (1/2)/B by positivity)
    let δ : ℝ≥0 := ⟨d,hd.le⟩
    have small : B * δ < (1/2:ℝ) := (lt_div_iff₀' hB).mp dB
    obtain ⟨A,R,hA,hR,exists_tent⟩ := tent n (δ := δ) hd
    let k := K + R
    have hk : 0 < k := add_pos (zero_lt_one.trans_le hK) hR
    refine ⟨4 * D * (A * (4 * Real.pi / w * (2 + B + k))), by positivity, ?_⟩
    intro ι _ X _ _ _ _ _ _ _ S T _ _ _ _ _ _ M N g p q r P Q f L a hp' hq' neg hn hn' hg
      hP hQ pd lip hf gf card hm
    have hp := hp'.toPresents
    have hq := hq'.toPresents
    have := hp.compact
    have := hq.compact
    obtain ⟨e,cr,he⟩ := Stitching.off hp' hq' neg
    have pass := cr.passage hp hq hw.le hP hQ
      (hp.isCompact_seam _).isClosed.isOpen_compl he
    obtain ⟨σ,fits,slow,hi,nn,sum,reach⟩ :=
      exists_tent hp hn (s := lacing M N) card (fun i => (hP i).zero)
    refine core_estimate (a := a) (fun _ hz _ hw => dist_le_two hz hw) hw
      (rig hp hw hP) (rig hq hw hQ) pass cr lip hf gf hD hB
      (tr hp' hn hg hP pd) (tr hq' hn' hg hQ pd)
      (ts hp' hn hg hP pd) small hk fits slow
      (fun i z hz h => hi i z hz (not_not.mp h)) nn sum ?_
    intro i h
    obtain ⟨b,hb,hd⟩ := reach i h
    obtain ⟨F,hF⟩ := hp.desc hf
    have lF : FaceLip L (fun i => F ∘ p i) := lip.congr fun i => (hF i).symm
    apply (dist_triangle _ (f b.1 (edge b.2 (1/2))) _).trans
    rw [show k = K + R from rfl, add_mul]
    refine add_le_add ((dist_comm ..).trans_le (hm b hb)) ?_
    have v := edge_mem b.2 (by show (1/2 : ℝ) ∈ Icc 0 1; constructor <;> norm_num)
    rw [← hF _ v, ← hF _ (hP i).zero, mul_comm]
    exact (lF.dist_le_tread (hd.trans_lt (lt_add_one R))).trans
      (mul_le_mul_of_nonneg_left hd L.coe_nonneg)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
