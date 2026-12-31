module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Bin
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Honest
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Page

/-! Clear test. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

/-- Test separation: when the first marker stays near m between low and
high, a low passive reading in F forces its high reading to stay in U. -/
structure Buffer (F U N : Set d.M) : Prop where
  small : MeasurableSet F
  large : MeasurableSet U
  active : MeasurableSet N
  sep {x x' y y'} : x ∈ N → x' ∈ N → y ∈ F → d.K x x' = d.K y y' → y' ∈ U

variable {d} {n : ℕ} {F U N K : Set d.M} {B : Box d.L} {r κ : ℝ}

private theorem Buffer.keep [WindowUp] [Weave]
    (b : d.Buffer F U N) (s : d.Site) (i : Probe.Index)
    (hK : MeasurableSet K) (kn : K ⊆ N)
    (active : s.Reads n (-1) (d.q.high i) B)
    (passive : s.Reads d.w 1 (d.g.D.shift r) (d.g.E.shift i.2)) :
    s.rect (d.base n) d.stock
      (s.sp _ (d.anchor n N i) ⊓ s.sp _ (d.cell n B K)) (s.sp _ (d.piece F r))
      ≤ s.right _ _ (s.sp _ (d.stockCell U i)) := by
  apply s.rect_cond_right
  intro e
  by_cases h : ∃ x' ∈ N, ∃ x ∈ K, d.K x' x = conj (d.c.ρ _ e)
  · right
    apply s.gap_cell passive b.small b.large
    obtain ⟨x', hx', x, hx, z⟩ := h
    apply d.v.len_rect_zero passive e (measurableSet_singleton _) (d.v.plus _ e)
      b.small b.large.compl
    intro y hy y' hy' (w : d.K y y' = _)
    apply hy'
    apply b.sep (kn hx) hx' hy
    have u : conj (d.K x' x) = d.K x x' := inner_conj_symm ..
    rw [← u, z, starRingEnd_self_apply, w]
  left
  exact d.v.len_rect_zero active e (measurableSet_singleton _) (d.v.minus _ e)
    b.active hK (fun x' hx' x hx z => h ⟨x',hx',x,hx,z⟩)

private theorem Bin.keep [WindowUp] [Weave]
    (z : d.Bin κ U) (b : d.Buffer F U N) (s : d.Site) (i : Probe.Index)
    (hK : MeasurableSet K) (kn : K ⊆ N)
    (active : s.Reads n (-1) (d.q.high i) B)
    (passive : s.Reads d.w 1 (d.g.D.shift r) (d.g.E.shift i.2))
    (good : rdist (d.stockCell U i) (z.Z i) ≤ κ) :
    rk (s.sp (d.base n) (d.anchor n N i) ⊓ s.sp _ (d.cell n B K)) *
        (rk (d.piece F r) - κ) ≤
      rk (s.sp (d.duet n) (z.test n N i) ⊓ s.sp _ (d.shard n B K F r)) := by
  let x := s.sp (d.base n) (d.anchor n N i) ⊓ s.sp _ (d.cell n B K)
  let y A := s.rect (d.base n) d.stock x (s.sp _ A)
  let P := d.piece F r
  have cap : y P ≤ y (d.stockCell U i) :=
    le_inf inf_le_left (b.keep _ _ hK kn active passive)
  have nn : 0 ≤ rk x := by
    simpa using rk_mono (bot_le (a := x))
  have loss : gap (y P) (y (z.Z i)) ≤ rk x * κ :=
    (gap_mono_left cap _).trans ((s.gap_rect_right ..).trans
      (mul_le_mul_of_nonneg_left ((gap_le_rdist ..).trans good) nn))
  rw [Bin.test, shard, s.sp_tensor, s.sp_tensor]
  apply le_trans _ (rk_mono (show y P ⊓ y (z.Z i) ≤ _ from
    le_inf (inf_le_right.trans (s.rect_mono _ _ inf_le_left le_rfl))
      (inf_le_left.trans (s.rect_mono _ _ inf_le_right le_rfl))))
  have rkP : rk (y P) = rk x * rk P := s.rk_rect_right ..
  change rk x * (rk P - κ) ≤ _
  rw [gap,rkP] at loss
  linarith

private theorem shard_fit (nw : d.w ≤ n) (hB : B ≤ d.g.D.shift r) :
    B.mass < d.width n :=
  ((mass_mono hB).trans_lt (d.Dfit r)).trans_le (d.wider nw)

theorem Bin.lower [EvalRank] [WindowUp] [Weave]
    (z : d.Bin κ U) (b : d.Buffer F U N)
    (nw : d.w ≤ n) (hB : B ≤ d.g.D.shift r)
    (hK : MeasurableSet K) (kn : K ⊆ N) :
    d.σ.real N * rk (d.shard n B K F r) -
      d.σ.real N * rk (d.cell n B K) * κ ≤ z.gain n N (d.shard n B K F r) := by
  have fit := shard_fit nw hB
  have lo : d.shard n B K F r ≤ (d.dual n).slot B := by
    rw [shard, SlotTape.slot_passive, up_apply]
    exact Sb.tensor_mono ((d.valid n).cell_le fit K) le_top
  obtain ⟨u,m,le⟩ := (d.faith_dual n).laws.payment (z.valid n N) fit lo
  have pay : (d.thin B).Mass (fun t =>
      rk ((d.site B t).sp (d.duet n) (z.test n N t.1) ⊓
        (d.site B t).sp _ (d.shard n B K F r))) u := m
  have got : (d.thin B).Mass (fun t =>
      rk ((d.site B t).sp (d.base n) (d.anchor n N t.1) ⊓
        (d.site B t).sp _ (d.cell n B K)))
      (d.σ.real N * rk (d.cell n B K)) := (d.faith n).overlap_cell fit b.active hK
  refine le_trans ?_ le
  rw [shard, Sb.rk_tensor, ← mul_assoc, ← mul_sub]
  apply (got.mul_const _).le pay
  filter_upwards [d.samples_reads fit, (d.samples_tendsto B).eventually z.good] with t a g
  exact z.keep b _ _ hK kn a
    ⟨d.g.de.lens d.g.short hB le_rfl d.probe a.toLens, a.mem, d.Dfit _, d.Efit _⟩ g.1

private theorem exists_N {m : d.M} (hF : IsCompact F) (hu : IsOpen U) (h : F ⊆ U) :
    ∃ N ∈ 𝓝 m, d.Buffer F U N := by
  have sep := d.v.separateK hF hu.isClosed_compl.isCompact (disjoint_compl_right.mono_left h)
  have t : Tendsto (fun x : d.M × d.M => d.K x.1 x.2) (𝓝 m ×ˢ 𝓝 m) (𝓝 1) := by
    rw [← nhds_prod_eq, ← (d.v.K_eq_one m m).mpr rfl]
    exact d.v.continuousK.tendsto _
  obtain ⟨a,ha,b,hb,h⟩ := mem_prod_iff.mp (t.eventually sep)
  obtain ⟨N, sub, op, mem⟩ := mem_nhds_iff.mp (inter_mem ha hb)
  refine ⟨N, op.mem_nhds mem, hF.measurableSet, hu.measurableSet, op.measurableSet, ?_⟩
  intro x x' y y' hx hx' hy eq
  by_contra bad
  exact h (show (x,x') ∈ a ×ˢ b from ⟨(sub hx).1,(sub hx').2⟩) y hy y' bad eq.symm

private theorem Buffer.mono (b : d.Buffer F U N) {N'} (h : N' ⊆ N) (hm : MeasurableSet N') :
    d.Buffer F U N' := ⟨b.small,b.large,hm, fun x y => b.sep (h x) (h y)⟩

variable [EvalRank] [TangentAPI] [GermExactAPI] [FloatingAPI]

private theorem shard_honest (nw : d.w ≤ n) (hB : B ≤ d.g.D.shift r)
    (hK : MeasurableSet K) (hF : MeasurableSet F) :
    d.Honest (d.duet n) (fun t => d.shard n (B.shift t) K F (r+t)) := by
  have x := d.mark_honest (shard_fit nw hB) hK
  have y := d.mark_honest (d.Dfit r) hF
  simp only [shard, d.tensor_rect, piece, ← shift_shift]
  exact (x.left (d.neutral _) (d.rank_pos _)).inf
    (y.right (d.neutral _) (d.rank_pos _)) (d.duet_neutral n)

variable [WindowUp] [Weave] {η θ : ℝ}

private theorem Bin.exists_collects
    (z : d.Bin κ U) (b : d.Buffer F U N) (nw : d.w ≤ n)
    {m} (nm : N ∈ 𝓝 m) (pos : 0 < θ) (small : κ ≤ θ * η) :
    ∃ c, d.Collects n m F η c ∧ (1-θ) * d.σ.real N * rk c ≤ z.gain n N c := by
  obtain ⟨c, clear, paid, cap⟩ := d.capture (d.duet_neutral n)
    (z.isGain n N) (z.bound n b.active) ((1-θ)*d.σ.real N)
  refine ⟨c, ⟨nw, clear, N, nm, ?_⟩, paid⟩
  intro K hK kn
  filter_upwards [d.g.high d.probe] with i h
  apply le_of_mul_le_mul_left _ (mul_pos pos (d.mass_pos nm))
  have lower t := z.lower b nw (show (d.q.high i).shift t ≤ d.g.D.shift (i.2 + t) by
    rw [← shift_shift]; exact shift_mono t h) hK kn
  have xr t : rk (d.cell n ((d.q.high i).shift t) K) = rk (d.anchor n K i) := by
    rw [cell, d.rk_cell (by rw [mass_shift]; exact shard_fit nw h) hK, anchor, cell,
      d.rk_cell (shard_fit nw h) hK, mass_shift]
  have test := cap _ (shard_honest nw h hK b.small)
    (d.σ.real N * rk (d.anchor n K i) * κ) (fun k => by
      specialize lower (-k)
      rw [xr] at lower
      rw [shard, Sb.rk_tensor, xr, piece] at lower ⊢
      simpa only [shard, piece, cell, d.rk_cell (d.Dfit _) b.small, mass_shift]
        using lower)
  rw [shift_zero, add_zero] at test
  linear_combination test + mul_le_mul_of_nonneg_left small
    (mul_nonneg (d.mass_pos nm).le (rk_nonneg (d.anchor n K i)))


variable (d) in
/-- Increasing the active width amortizes passive budget. -/
theorem collect (m : d.M) {F G} (hF : IsCompact F) (hG : IsCompact G)
    (hd : Disjoint F G) (pos : 0 < η) :
    ∀ᶠ n in atTop, ∃ c c', d.Collects n m F η c ∧ d.Collects n m G η c' ∧
      rk (c ⊓ c') ≤ η * d.width n := by
  obtain ⟨U,o,fu,cl⟩ := normal_exists_closure_subset
    hF.isClosed hG.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.mpr hd)
  let U' := (closure U)ᶜ
  have gu : G ⊆ U' := fun _ x y => cl y x
  have sep : Disjoint U U' := disjoint_compl_right.mono_left subset_closure
  obtain ⟨N₁,n₁,b₁⟩ := exists_N (m := m) hF o fu
  obtain ⟨N₂,n₂,b₂⟩ := exists_N (m := m) hG isClosed_closure.isOpen_compl gu
  let N := N₁ ∩ N₂
  have nm : N ∈ 𝓝 m := inter_mem n₁ n₂
  have meas := b₁.active.inter b₂.active
  have e := d.mass_pos nm
  have r := d.rank_pos d.w
  let θ := η / 6 / d.stock.rank
  have θpos : 0 < θ := by unfold θ; positivity
  have θeq : θ * d.stock.rank = η / 6 := div_mul_cancel₀ _ r.ne'
  let κ := min (θ * η) (η/12)
  have κpos : 0 < κ := lt_min (by positivity) (by positivity)
  obtain ⟨z⟩ := d.bin κpos b₁.large
  obtain ⟨z'⟩ := d.bin κpos b₂.large
  filter_upwards [eventually_ge_atTop d.w,
    d.wide.eventually (eventually_ge_atTop ((z.budget + z'.budget) / (η/3 * d.σ.real N)))]
    with n nw big
  rw [div_le_iff₀ (by positivity)] at big
  obtain ⟨c,h,p⟩ := z.exists_collects (b₁.mono inter_subset_left meas)
    nw nm θpos (min_le_left ..)
  obtain ⟨c',h',p'⟩ := z'.exists_collects (b₂.mono inter_subset_right meas)
    nw nm θpos (min_le_left ..)
  refine ⟨c,c',h,h',?_⟩
  have est (x : (d.duet n).Cut) : θ * rk x ≤ η/6 * d.width n := by
    apply (mul_le_mul_of_nonneg_left (rk_mono le_top) θpos.le).trans
    have : rk (⊤ : (d.duet n).Cut) = (d.duet n).rank := Sb.rk_top _
    rw [this, d.duet_rank, ← θeq]; exact le_of_eq (by ring)
  have a := mul_le_mul_of_nonneg_left (est c) e.le
  have a' := mul_le_mul_of_nonneg_left (est c') e.le
  have k := mul_le_mul_of_nonneg_right (show κ ≤ η/12 from min_le_right ..)
    (mul_nonneg (d.width_pos n).le e.le)
  have g := z.paired z' n sep meas c c'
  apply le_of_mul_le_mul_left _ e
  linear_combination p + p' + g + a + a' + 4*k + big +
    d.σ.real N * rk_sup_add_rk_inf c c'

variable (d) in
theorem visible : d.Visible where
  collect m _ _ hF hG hd _ pos := d.collect m hF hG hd pos
  payment n A ha pa _ fit _ hx {K} hK := by
    have v := d.faith_passive n ha pa
    obtain ⟨r,m,h⟩ := v.laws.payment (v.test K) fit hx
    exact ⟨r,m,h.trans (v.bound hK _)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
