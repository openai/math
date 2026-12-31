module

public import OAI.NumberTheory.Langlands.MerVertical

/-!
# Algebra of vertical growth
-/

public section

namespace OAI.NumberTheory.Langlands

open Filter Set

variable {s t : Set ℝ}

lemma eventually_verticalEnd {p : ℂ → Prop} :
    (∀ᶠ z in verticalEnd s, p z) ↔
      ∃ T, ∀ z : ℂ, z.re ∈ s → T ≤ |z.im| → p z := by
  rw [verticalEnd, inf_comm, eventually_inf_principal, eventually_comap]
  rw [eventually_atTop]
  simp

  refine exists_congr fun T ↦ ⟨fun h z hz hT ↦ h _ hT z rfl hz, ?_⟩
  rintro h _ hT z rfl hz
  exact h z hz hT

lemma verticalEnd_ge (s : Set ℝ) (T : ℝ) :
    ∀ᶠ z in verticalEnd s, T ≤ |z.im| :=
  eventually_verticalEnd.mpr ⟨T, fun _ _ h ↦ h⟩

lemma verticalEnd_mem (s : Set ℝ) : ∀ᶠ z in verticalEnd s, z.re ∈ s :=
  eventually_verticalEnd.mpr ⟨0, fun _ h _ ↦ h⟩

lemma verticalEnd_mono (h : s ⊆ t) : verticalEnd s ≤ verticalEnd t := by
  unfold verticalEnd
  refine inf_le_inf_right _ (principal_mono.mpr ?_)
  exact fun _ hz ↦ h hz

namespace Mer

variable {f g : Mer} {k l : ℤ}

lemma VerticalBound.mono (h : f.VerticalBound t k) (hsub : s ⊆ t) :
    f.VerticalBound s k := h.filter_mono (verticalEnd_mono hsub)

lemma VerticalBound.of_le (h : f.VerticalBound s k) (hle : k ≤ l) : f.VerticalBound s l := by
  filter_upwards [h, verticalEnd_ge s 1] with z hz h1
  exact ⟨hz.1, hz.2.trans (zpow_le_zpow_right₀ h1 hle)⟩

open scoped Topology

/-- It suffices to give the size bound: a pole would already contradict boundedness on a
(short) vertical segment. -/
lemma VerticalBound.of_bound (h : ∀ᶠ z in verticalEnd s, ‖f z‖ ≤ |z.im| ^ k) :
    f.VerticalBound s k := by
  obtain ⟨T, hT⟩ := eventually_verticalEnd.mp h
  filter_upwards [verticalEnd_ge s (T + 1), verticalEnd_ge s 1,
    verticalEnd_mem s] with z ht h1 hz
  have ht' := (lt_add_of_pos_right T zero_lt_one).trans_le ht
  refine ⟨mem_Reg_iff.mpr (le_of_not_gt fun hneg ↦ ?_), hT z hz ht'.le⟩
  let L : ℝ → ℂ := fun t ↦ z + t * Complex.I
  have re (t) : (L t).re = z.re := by simp [L]
  have d : Tendsto L (𝓝[≠] 0) (𝓝 z) := by
    simpa [ContinuousWithinAt, L] using (show Continuous L by unfold L; fun_prop).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) (x := 0)
  have d' : Tendsto L (𝓝[≠] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ d
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [L] using ht
  have bad := tendsto_norm_cobounded_atTop.comp
    ((tendsto_cobounded_of_meromorphicOrderAt_neg hneg).comp d')

  have dz := Complex.continuous_im.abs.continuousAt.tendsto.comp d
  have dk := dz.zpow₀ k (.inl (zero_lt_one.trans_le h1).ne')
  let B := |z.im| ^ k + 1
  have hB : |z.im| ^ k < B := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨t, ht, hk, hp⟩ := ((dz.eventually (le_mem_nhds ht')).and
    ((dk.eventually (gt_mem_nhds hB)).and (bad.eventually (eventually_ge_atTop B)))).exists
  exact (hT (L t) (by rwa [re]) ht).not_gt (hk.trans_le hp)

lemma VerticalBound.of_const_mul {C : ℝ}
    (h : ∀ᶠ z in verticalEnd s, ‖f z‖ ≤ C * |z.im| ^ k) :
    f.VerticalBound s (k + 1) := by
  apply of_bound
  filter_upwards [h, verticalEnd_ge s C, verticalEnd_ge s 1] with z hz hC h1
  refine hz.trans ?_
  rw [zpow_add₀ (zero_lt_one.trans_le h1).ne', zpow_one, mul_comm]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

lemma VerticalBound.add (hf : f.VerticalBound s k) (hg : g.VerticalBound s k) :
    (f + g).VerticalBound s (k + 1) := by
  apply of_const_mul (C := 2)
  filter_upwards [hf, hg] with z hf hg
  rw [add_apply_reg hf.1 hg.1, two_mul]
  exact norm_add_le_of_le hf.2 hg.2

lemma VerticalBound.mul (hf : f.VerticalBound s k) (hg : g.VerticalBound s l) :
    (f * g).VerticalBound s (k + l) := by
  filter_upwards [hf, hg, verticalEnd_ge s 1] with z hf hg h1
  rw [mul_apply_reg hf.1 hg.1, norm_mul, zpow_add₀ (zero_lt_one.trans_le h1).ne']
  exact ⟨(Reg z).mul_mem hf.1 hg.1, mul_le_mul hf.2 hg.2 (by positivity) (by positivity)⟩

lemma IsVerticalRapidOn.poly (hf : f.IsVerticalRapidOn s) : f.IsVerticalPolyOn s :=
  ⟨0, hf 0⟩

lemma IsVerticalPolyOn.mono (hf : f.IsVerticalPolyOn t) (hsub : s ⊆ t) :
    f.IsVerticalPolyOn s :=
  hf.imp fun _ h ↦ h.mono hsub

lemma IsVerticalRapidOn.mono (hf : f.IsVerticalRapidOn t) (hsub : s ⊆ t) :
    f.IsVerticalRapidOn s := fun k ↦ (hf k).mono hsub

lemma IsVerticalPolyOn.add (hf : f.IsVerticalPolyOn s) (hg : g.IsVerticalPolyOn s) :
    (f + g).IsVerticalPolyOn s := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨_, (hk.of_le (le_max_left k l)).add (hl.of_le (le_max_right k l))⟩

lemma IsVerticalPolyOn.mul (hf : f.IsVerticalPolyOn s) (hg : g.IsVerticalPolyOn s) :
    (f * g).IsVerticalPolyOn s := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  exact ⟨_, hk.mul hl⟩

lemma IsVerticalRapidOn.add (hf : f.IsVerticalRapidOn s) (hg : g.IsVerticalRapidOn s) :
    (f + g).IsVerticalRapidOn s := by
  intro k
  simpa using (hf (k - 1)).add (hg (k - 1))

lemma IsVerticalRapidOn.mul (hf : f.IsVerticalRapidOn s) (hg : g.IsVerticalPolyOn s) :
    (f * g).IsVerticalRapidOn s := by
  obtain ⟨l, hl⟩ := hg
  intro k
  simpa using (hf (k - l)).mul hl

lemma IsVerticalPolyOn.of_bounded {C : ℝ}
    (h : ∀ᶠ z in verticalEnd s, ‖f z‖ ≤ C) : f.IsVerticalPolyOn s :=
  ⟨_, VerticalBound.of_const_mul (k := 0) (C := C) (by simpa using h)⟩

lemma IsVerticalRapid.poly (hf : f.IsVerticalRapid) : f.IsVerticalPoly :=
  fun a b ↦ (hf a b).poly

lemma IsVerticalPoly.add (hf : f.IsVerticalPoly) (hg : g.IsVerticalPoly) :
    (f + g).IsVerticalPoly := fun a b ↦ (hf a b).add (hg a b)

lemma IsVerticalPoly.mul (hf : f.IsVerticalPoly) (hg : g.IsVerticalPoly) :
    (f * g).IsVerticalPoly := fun a b ↦ (hf a b).mul (hg a b)

lemma IsVerticalRapid.add (hf : f.IsVerticalRapid) (hg : g.IsVerticalRapid) :
    (f + g).IsVerticalRapid := fun a b ↦ (hf a b).add (hg a b)

lemma IsVerticalRapid.mul (hf : f.IsVerticalRapid) (hg : g.IsVerticalPoly) :
    (f * g).IsVerticalRapid := fun a b ↦ (hf a b).mul (hg a b)

lemma isVerticalPoly_const (c : ℂ) : (const c).IsVerticalPoly :=
  fun _ _ ↦ .of_bounded (C := ‖c‖) (.of_forall fun _ ↦ le_rfl)

private lemma compact_ratio (k : ℤ) : ∃ K, ∀ x y : ℝ, 0 < x →
    x / 2 ≤ y → y ≤ 2 * x → y^k ≤ K * x^k := by
  have h : ContinuousOn (fun x : ℝ ↦ x^k) (Icc (1/2) 2) := by
    apply continuousOn_id.zpow₀
    exact fun _ hx ↦ .inl (ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le hx.1))
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image h
  refine ⟨K, fun x y hx h1 h2 ↦ ?_⟩
  rw [← div_le_iff₀ (zpow_pos hx k), ← div_zpow]
  exact hK ⟨_, ⟨(le_div_iff₀ hx).mpr (by linarith),
    (div_le_iff₀ hx).mpr h2⟩, rfl⟩

lemma VerticalBound.comp {C : ℝ} (hf : f.VerticalBound t k)
    {φ : ℂ → ℂ} (hφ : ∀ z : ℂ, ‖g z‖ = ‖f (φ z)‖)
    (hmap : ∀ z : ℂ, z.re ∈ s → (φ z).re ∈ t)
    (hb : ∀ z : ℂ, abs (|(φ z).im| - |z.im|) ≤ C) :
    g.VerticalBound s (k + 1) := by
  obtain ⟨K, hK⟩ := compact_ratio k
  apply of_const_mul (C := K)
  obtain ⟨T, hT⟩ := eventually_verticalEnd.mp hf
  filter_upwards [verticalEnd_ge s (2 * C), verticalEnd_ge s (T+C),
    verticalEnd_ge s 1, verticalEnd_mem s] with z hC hz h1 hs
  obtain ⟨lo, hi⟩ := abs_le.mp (hb z)
  rw [hφ]
  exact (hT (φ z) (hmap z hs) (by linarith)).2.trans (hK _ _
    (zero_lt_one.trans_le h1) (by linarith) (by linarith))

lemma VerticalBound.translate (hf : f.VerticalBound t k) (c : ℂ)
    (hst : MapsTo (· + c.re) s t) :
    (Mer.translate c f).VerticalBound s (k + 1) :=
  hf.comp (φ := (· + c)) (C := |c.im|) (fun _ ↦ rfl)
    (fun z hz ↦ hst hz) fun z ↦ by
    simpa using abs_abs_sub_abs_le_abs_sub (z+c).im z.im

lemma VerticalBound.reflect (hf : f.VerticalBound t k) (c : ℂ)
    (hst : MapsTo (c.re - ·) s t) :
    (Mer.reflect c f).VerticalBound s (k + 1) :=
  hf.comp (φ := (c - ·)) (C := |c.im|) (fun _ ↦ rfl)
    (fun z hz ↦ by simpa using hst hz) fun z ↦ by
    simpa using abs_abs_sub_abs_le_abs_sub (c-z).im (-z.im)

private lemma maps_translate (c : ℂ) (a b : ℝ) :
    MapsTo (· + c.re) (Icc a b) (Icc (a + c.re) (b + c.re)) :=
  fun _ hx ↦ ⟨by dsimp; linarith [hx.1, hx.2], by dsimp; linarith [hx.1, hx.2]⟩

lemma IsVerticalPoly.translate (hf : f.IsVerticalPoly) (c : ℂ) :
    (Mer.translate c f).IsVerticalPoly := by
  intro a b
  obtain ⟨k, h⟩ := hf (a + c.re) (b + c.re)
  exact ⟨_, h.translate c (maps_translate c a b)⟩

lemma IsVerticalRapid.translate (hf : f.IsVerticalRapid) (c : ℂ) :
    (Mer.translate c f).IsVerticalRapid := by
  intro a b k
  simpa using (hf _ _ (k - 1)).translate c (maps_translate c a b)

private lemma maps_reflect (c : ℂ) (a b : ℝ) :
    MapsTo (c.re - ·) (Icc a b) (Icc (c.re - b) (c.re - a)) :=
  fun _ hx ↦ ⟨by dsimp; linarith [hx.1, hx.2], by dsimp; linarith [hx.1, hx.2]⟩

lemma IsVerticalPoly.reflect (hf : f.IsVerticalPoly) (c : ℂ) :
    (Mer.reflect c f).IsVerticalPoly := by
  intro a b
  obtain ⟨k, h⟩ := hf (c.re - b) (c.re - a)
  exact ⟨_, h.reflect c (maps_reflect c a b)⟩

lemma IsVerticalRapid.reflect (hf : f.IsVerticalRapid) (c : ℂ) :
    (Mer.reflect c f).IsVerticalRapid := by
  intro a b k
  simpa using (hf _ _ (k - 1)).reflect c (maps_reflect c a b)

end Mer

end OAI.NumberTheory.Langlands
