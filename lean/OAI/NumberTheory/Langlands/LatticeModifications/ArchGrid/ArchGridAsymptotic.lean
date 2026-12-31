module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Real placement estimates

The elementary centered grids of `ArchGrid` give the two matching
counts of Paper 4 (`rates:resolutions`).
-/

open Filter Real Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

variable {I : Type*} {U : UFrame I} {m : I → Micro} {ℓ : I → ℝ}
variable (hm : BigMicro U m) (hl : ∀ᶠ i in U.f, Side (m i) (ℓ i))
  (x : Chip) (hw : ∀ᶠ i in U.f, Wide x (m i) (ℓ i)) (q : Gears) {δ : ℝ} (hδ : 0 < δ)

include hm

/-- Any length asymptotic to the planned offset side is allowed. -/
public lemma side_eventually (h : Tendsto (fun i => ℓ i / x.side (m i)) U.f (𝓝 1)) :
    ∀ᶠ i in U.f, Wide x (m i) (ℓ i) := by
  have h₁ := h.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  have h₂ := h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  change ∀ᶠ i in U.f, 1/2 < _ at h₁
  change ∀ᶠ i in U.f, _ < 2 at h₂
  have lo : ∀ᶠ i in U.f, exp (-((m i).lg ^ (7.6 : ℝ))) ≤ ℓ i := by
    growth [hm.scale,hm.side x,h₁]
  filter_upwards [lo,h₂] with i p b
  exact ⟨p, le_max_of_le_right ((div_lt_iff₀ (x.side_pos _)).mp b).le⟩

include hl in
public lemma narrow_small : Tendsto ℓ U.f (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, hl.mono (fun _ h => h.pos)⟩
  intro ε hp
  simp only [dist_zero_right,Real.norm_eq_abs]
  growth unfold [Side] [hm.scale,hl,hp]

include hw

public lemma side_small : Tendsto ℓ U.f (𝓝[>] 0) := by
  have t : Tendsto (fun i => exp (-((m i).lg ^ 5))) U.f (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr
      ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp hm.lg))
  have v := t.max (((hm.side_small x).mono_right nhdsWithin_le_nhds).const_mul 2)
  rw [mul_zero,max_self] at v
  exact tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero' (hw.mono fun _ h => h.pos.le) (hw.mono fun _ h => h.2) v,
      hw.mono fun _ h => h.pos⟩

public lemma slack_small : Tendsto (fun i => slack (m i) (ℓ i)) U.f (𝓝 0) := by
  simpa [slack] using ((side_small hm x hw).mono_right nhdsWithin_le_nhds).sqrt.add
    (tendsto_inv_atTop_zero.comp hm.lg)

public lemma margins :
    ∀ᶠ i in U.f, exp (-((m i).lg ^ (7.6 : ℝ))) ≤ ℓ i ∧ ℓ i ≤ 1 :=
  (hw.mono fun _ h => h.1).and
    (((side_small hm x hw).mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds one_pos))

public lemma factor_bounds :
    ∀ᶠ i in U.f, 1 ≤ factor q x (m i) (ℓ i) ∧
      factor q x (m i) (ℓ i) ≤ exp ((m i).lg ^ (8.2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos q.g with h|h
  · refine Eventually.of_forall fun i => ?_
    simp only [factor,Gears.density,h,pow_zero,mul_one,inv_mul_cancel₀ q.haar_pos.ne']
    exact ⟨le_rfl,one_le_exp_iff.mpr (by positivity)⟩
  · apply Eventually.and <;>
      growth unfold [factor] [hm.scale,hm.density q x h,margins hm x hw,h,q.haar_pos]

section Counts

omit hm hw in
private lemma tiles_count {s r : I → ℝ} (hs : Tendsto s U.f atTop) (hr : Tendsto r U.f (𝓝 1)) :
    Tendsto (fun i => ((⌊s i * r i⌋₊ + 1 : ℕ) : ℝ) / s i) U.f (𝓝 1) := by
  have pos := hs.eventually (eventually_gt_atTop 0)
  have upper := hr.add (tendsto_const_nhds (x := 1) |>.div_atTop hs)
  rw [add_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr upper ?_ ?_
  · filter_upwards [pos] with i hi
    rw [le_div_iff₀' hi,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · filter_upwards [pos,hr.eventually (lt_mem_nhds one_pos)] with i hi hp
    rw [Nat.cast_add,Nat.cast_one,add_div]
    exact add_le_add ((div_le_iff₀' hi).mpr (Nat.floor_le (mul_pos hi hp).le)) le_rfl

omit hm hw in
private lemma raw_count {s : I → ℝ} (hs : Tendsto s U.f atTop) :
    Tendsto (fun i => ((⌊s i⌋₊ + 1 : ℕ) : ℝ) / s i) U.f (𝓝 1) := by
  simpa only [mul_one] using tiles_count hs (tendsto_const_nhds (x := 1))

omit hw in
include hδ in
public lemma low_count :
    Tendsto (fun i => count (m i) δ / (span (m i) / δ)) U.f (𝓝 1) := by
  apply raw_count
  apply tendsto_atTop.2
  intro a
  growth unfold [span] [hm.scale,hδ]

public lemma low_tiles :
    Tendsto (fun i => (lowN q x (m i) (ℓ i) : ℝ) / (ℓ i / (span (m i) / scale q x (m i))))
      U.f (𝓝 1) := by
  have hc := ((slack_small hm x hw).const_mul 2).const_add 1
  rw [mul_zero,add_zero] at hc
  have hi := hc.inv₀ one_ne_zero
  rw [inv_one] at hi
  have hs : Tendsto (fun i => ℓ i / (span (m i) / scale q x (m i))) U.f atTop := by
    apply tendsto_atTop.2
    intro a
    growth unfold [scale,span] [hm.scale,hm.scan q x,hm.gain,margins hm x hw]
  simpa only [lowN,div_eq_mul_inv] using tiles_count hs hi

include hδ in
/-- Total lower list size. -/
public lemma list_count :
    Tendsto (fun i => Fintype.card (ListIdx q x (m i) (ℓ i) δ) *
      (δ / √(2*π))^q.g / factor q x (m i) (ℓ i)) U.f (𝓝 1) := by
  have t := ((low_tiles hm x hw q).mul (low_count hm hδ)).pow q.g
  rw [mul_one,one_pow] at t
  apply t.congr'
  filter_upwards [hw] with i hi
  have := hi.pos
  simp only [ListIdx,LowTile,SubGrid,LowIdx,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,factor_eq]
  simp only [← mul_pow, ← div_pow]
  congr 1
  field_simp

include hδ in
public lemma list_bound :
    ∀ᶠ i in U.f, (Fintype.card (ListIdx q x (m i) (ℓ i) δ) : ℝ) ≤ exp ((m i).lg ^ 9) := by
  have r := (list_count hm x hw q hδ).eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))
  change ∀ᶠ i in U.f, _ < 2 at r
  growth [hm.scale,factor_bounds hm x hw q,hδ,pi_pos,r]

omit hw in
include hl in
/-- The upper tile count. -/
public lemma cover_count (q : Gears) (x : Chip) (hδ : 0 < δ) :
    Tendsto (fun i => Fintype.card (CoverTile q x (m i) (ℓ i) δ) *
      (δ / √(2*π))^q.g / factor q x (m i) (ℓ i)) U.f (𝓝 1) := by
  have hs : Tendsto (fun i => scale q x (m i) * ℓ i / δ) U.f atTop := by
    apply tendsto_atTop.2
    intro a
    growth unfold [scale,Side] [hm.scale,hm.gain,hm.scan q x,hδ,hl]
  have t := (raw_count hs).pow q.g
  rw [one_pow] at t
  apply t.congr'
  filter_upwards [hl] with i hi
  have := hi.pos
  simp only [CoverTile,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,factor_eq]
  simp only [← mul_pow, ← div_pow]
  congr 1
  unfold coverN
  field_simp

end Counts

section Geometry

variable {H : Type} [Group H] [TopologicalSpace H]

structure ChartOK {d : ℕ} (C : CubeChart H d) (ℓ : ℝ) : Prop where
  pos : 0 < ℓ
  bound (h) : h ∈ C.cube ℓ → ‖C.coord h‖ ≤ ℓ / 2
  exact (v) : ‖v‖ ≤ ℓ / 2 → C.coord (C.atPt v) = v

lemma chart_ok {d : ℕ} {C : CubeChart H d} (hc : C.Local) :
    ∀ᶠ i in U.f, ChartOK C (ℓ i) := by
  obtain ⟨ε,hε,e⟩ := Metric.eventually_nhds_iff.mp hc.exact
  have t := (tendsto_nhdsWithin_iff.mp (side_small hm x hw)).1
  filter_upwards [hw,t.eventually hc.bound,t.eventually (gt_mem_nhds hε)] with i h b ε'
  exact ⟨h.pos,b,fun _ hv => e (by rw [dist_zero_right]; linarith)⟩

omit hm hw [Group H] [TopologicalSpace H] in
lemma ChartOK.center_coord {d n : ℕ} [NeZero n] {C : CubeChart H d}
    {ℓ : ℝ} (ok : ChartOK C ℓ) (t : Fin d → Fin n) :
    C.coord (center C ℓ t) = mid ℓ t :=
  ok.exact _ ((mid_bound ok.pos t).trans (by
    linarith [show 0 ≤ ℓ/n from div_nonneg ok.pos.le (by positivity)]))

omit hm hw [Group H] [TopologicalSpace H] in
public lemma norm_coord_sub {d : ℕ} (C : CubeChart H d) (m : Micro) (u v : H) :
    ‖coord q x m C u - coord q x m C v‖ = scale q x m * ‖C.coord u - C.coord v‖ := by
  rw [coord,coord, ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (scale_pos ..)]

public lemma cover_eventually {C : CubeChart H q.g} (hc : C.Local) :
    ∀ᶠ i in U.f, ∀ K, 0 < K → CoverOK q x (m i) (ℓ i) K C := by
  filter_upwards [chart_ok hm x hw hc] with i ok
  intro K hp h hh
  let n := coverN q x (m i) (ℓ i) K
  obtain ⟨t,ht⟩ := mid_near n ok.pos (ok.bound _ hh)
  refine ⟨t,?_⟩
  rw [norm_coord_sub,ok.center_coord,norm_sub_rev]
  apply (mul_le_mul_of_nonneg_left ht (scale_pos ..).le).trans
  have npos := NeZero.pos n
  have : scale q x (m i) * ℓ i / K ≤ n := by
    simp only [n,coverN,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  field_simp at this ⊢
  linarith

end Geometry

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
