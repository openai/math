module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.MeetVolume
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.BoardOps
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Reweighting
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.InnovationProof

/-!
# Fixed-scale two-circle comparisons

Use actual windows and the meet-volume estimate at good windows.
Retain even the half-width tax.

Reuses/adapts OAI.NumberTheory.Transcendence.PeriodRelations Window & Winding (also via previous version of
Wide e.g. RMS; suffix count like Winding.Read).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT Window Metric Filter Topology
open SurfaceEnergy.JetCost Winding MeasureTheory

public lemma rms_div {P : ℕ} (f : Fin P → ℝ) {u : ℝ} (h : 0 ≤ u) :
    √((∑ p, (f p / u)^2) / P) = rms f / u := by
  simp_rw [div_pow]
  rw [← Finset.sum_div,div_right_comm, Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq h]
  rfl

namespace CircleBounds

private lemma suffix_bound {P : ℕ} {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k)
    (d : Fin P → ℝ) (h : ∀ p, d p ≤ k)
    (loss : ∀ p, 0 < d p → P - (p.val : ℝ) ≤ m) :
    ∑ p, d p ≤ m * k := by
  let s := Finset.univ.filter (fun p => 0 < d p)
  have c : (s.card : ℝ) ≤ m := by
    rcases s.eq_empty_or_nonempty with e|e
    · simpa [e]
    let p := s.min' e
    refine le_trans ?_ (loss p (Finset.mem_filter.mp (s.min'_mem e)).2)
    rw [← Nat.cast_sub p.isLt.le, ← Fin.card_Ici]
    exact Nat.cast_le.mpr (Finset.card_le_card fun _ hp =>
      Finset.mem_Ici.mpr (Finset.min'_le _ _ hp))
  calc
    _ ≤ ∑ p, (if 0 < d p then k else 0) := Finset.sum_le_sum fun p _ => by
      split
      · apply h
      · exact le_of_not_gt ‹_›
    _ = (s.card : ℝ) * k := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

variable {ι : Type} {L R S T μ u b r : ℝ} {w : Board ι}

def Saved (L u μ : ℝ) (p : Fin w.P) : Prop :=
  4*L ≤ (w.P - (p.val : ℝ) - 1) * μ * u

private lemma suffix_size (hu : 0 < u) (hμ : 0 < μ) (p : Fin w.P) (h : ¬Saved L u μ p) :
    w.P - (p.val : ℝ) ≤ w.P * flaw w L u μ := by
  have hP : 0 < (w.P : ℝ) := by exact_mod_cast NeZero.pos w.P
  rw [flaw, mul_min_of_nonneg _ _ hP.le]
  refine le_min (by simp) ?_
  rw [show (_:ℝ) = 4*L/(μ*u) + 1
    from show w.P * (4*L/(w.P*μ*u)+1/w.P) = _ by field_simp]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity), ← mul_assoc]
  exact (not_le.mp h).le

section
variable {Y : Type*} [Lattice Y] [Book Y]

private structure Visible (L b R : ℝ) (C : Y) (x : Fin w.P → Y) : Prop where
  lower p : shift C (-(2*(L*R))) ≤ x p
  upper p : x p ≤ shift C (2*(L*R)+b*R)
  budget : ∑ p, vol (x p) ≤ w.P * (vol C + b*R/2)

variable {C : Y} {x y : Fin w.P → Y}

private lemma Visible.bridge (hx : Visible L b R C x) (hy : Visible L b R C y) (p) :
    x p ≤ shift (y p) ((4*L+b)*R) := by
  refine (hx.upper p).trans (le_trans ?_ (shift_mono_left _ (hy.lower p)))
  beta_reduce
  rw [shift_shift]
  exact le_of_eq (congrArg _ (by ring))

private lemma Visible.gaps (hL : 0 < L) (hR : 0 < R) (hu : 0 < u) (hμ : 0 < μ)
    (hx : Visible L b R C x) (hy : Visible L b R C y)
    (safe : ∀ p, Saved L u μ p → vol C ≤ vol (x p ⊓ y p)) :
    (∑ p, (gap (x p) (y p) + gap (y p) (x p))) / w.P / R ≤ b + 8*L*flaw w L u μ := by
  have hP : 0 < (w.P : ℝ) := by exact_mod_cast NeZero.pos w.P
  have deficit : ∑ p, (vol C - vol (x p ⊓ y p)) ≤ w.P * flaw w L u μ * (4*L*R) := by
    refine suffix_bound (by unfold flaw; positivity) (by positivity) _ ?_
      (fun p hp => suffix_size hu hμ p (fun e => (sub_pos.mp hp).not_ge (safe p e)))
    intro p
    have i := vol_mono (le_inf (hx.lower p) (hy.lower p))
    rw [vol_shift] at i
    linarith [mul_pos hL hR]
  rw [div_le_iff₀ hR, div_le_iff₀ hP]
  simp_rw [gap_eq_inf, inf_comm (y _) (x _), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at deficit
  linear_combination hx.budget + hy.budget + 2 * deficit

private lemma Visible.square [MetricSpace Y] [Priced Y]
    (hL : 0 < L) (hR : 0 < R) (hb : 0 ≤ b)
    (hx : Visible L b R C x) (hy : Visible L b R C y)
    {e : ℝ} (g : (∑ p, (gap (x p) (y p) + gap (y p) (x p))) / w.P / R ≤ e) :
    (∑ p, (dist (x p) (y p) / R)^2) / w.P ≤ (4*L+b)*e := by
  have s p : Strip (x p) (y p) ((4*L+b)*R) := ⟨hx.bridge hy p,hy.bridge hx p⟩
  have k := Finset.sum_le_sum (s := Finset.univ) (fun p _ => (s p).dist_sq_le)
  rw [← Finset.mul_sum] at k
  have hP : 0 < (w.P : ℝ) := by exact_mod_cast NeZero.pos w.P
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g (by positivity))
  simp_rw [div_pow, ← Finset.sum_div]
  refine (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right k (sq_nonneg _)) hP.le).trans_eq ?_
  field_simp
end

variable [InterpolationSystem] {F : Pod ι} {c : Pitch F} {s : c.Stock} {X : Safe F.C.mood}
variable {G : ℂ → s.P X} {D : s.P X}

private lemma Bright.visible [Mask.Full c.m] {q d : ℝ} {z : ι → ℂ}
    {B : Point w s X → Point w s X}
    (l : Bright z q B) (le : q ≤ b*R) (g : DiskInput S L R G D)
    (hc : Batch.Cheap F.W.toPace w.all) (hn : Tendsto w.N F.b.U atTop)
    (hd : radius d < Real.exp (-4*S/5))
    {τ y} (hy : w.Captures G d τ y) :
    Visible L b R (s.copies _ (G 0)) (fun p => B (w.I p y)) := by
  have bd p := l.bounds _ _ (hy.span g hd hc p)
  refine ⟨fun p => (bd p).1, fun p => (bd p).2.trans (shift_mono_right _ (by gcongr)), ?_⟩
  simp_rw [l.tax]
  rw [Finset.sum_add_distrib, w.partition, (hy.values (g.slice hd) hc hn).1, g.volume hd,
    w.rack_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_add]
  gcongr

omit [InterpolationSystem] in
private lemma Saved.tail {v : ℝ} {p : Fin w.P} (k : Saved L u μ p) (uv : u ≤ v)
    (hμ : 0 < μ) (hR : 0 < R)
    (lim : Tendsto (fun i => F.b.t i * w.m i / R) F.b.U (𝓝 μ)) :
    SafeTail F.W.thermalScale w.m (L*R) v p := by
  let n := w.P - (p.val : ℝ) - 1
  have pn : 0 ≤ n :=
    sub_nonneg.mpr (le_sub_iff_add_le'.mpr (by exact_mod_cast p.isLt))
  intro b hb
  rw [← mul_assoc] at hb
  have large : b < n * μ * v * R :=
    hb.trans_le (mul_le_mul_of_nonneg_right (le_trans k (by gcongr)) hR.le)
  filter_upwards [(((lim.const_mul n).mul_const v).mul_const R).eventually
    (le_mem_nhds large)] with i hi
  change b ≤ F.b.t i * (n * _ * v)
  exact hi.trans_eq (by field_simp)

private lemma telescope {z₁ z₂ : ι → ℂ} {c₁ c₂ err : ℝ}
    {B₁ B₂ : Point w s X → Point w s X}
    {y₁ y₂ : s.P (w.Belt F ◇ X)}
    (l₁ : Lens w z₁ c₁ B₁) (l₂ : Lens w z₂ c₂ B₂)
    (hR : 0 < R) (hb : 0 ≤ b) (q₁ : c₁ ≤ b*R) (q₂ : c₂ ≤ b*R)
    (e : (∑ p, (dist (B₁ (w.I p y₁)) (B₂ (w.I p y₂)) / R)^2) / w.P ≤ err)
    (C : s.P X) :
    √((∑ p, (dist (w.I p y₁) (s.copies _ C) / R)^2) / w.P) ≤
      dist y₂ (s.copies _ C) / R + 2*b + √err := by
  let t := s.copies (w.Rack F) C
  let f p := dist (B₁ (w.I p y₁)) (B₂ (w.I p y₂)) / R
  let g p := dist (w.I p y₂) t / R
  have hf : rms f ≤ √err := Real.sqrt_le_sqrt e
  have hg : rms g ≤ dist y₂ (s.copies _ C) / R := by
    unfold g t rms
    rw [rms_div _ hR.le]
    apply div_le_div_of_nonneg_right _ hR.le
    have k := w.I_dist y₂ (s.copies _ C)
    simp_rw [w.I_copies] at k
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg,k⟩
  have loop : dist (B₂ t) (B₁ t) / R ≤ 2*b := by
    rw [div_le_iff₀ hR, mul_assoc, two_mul]
    refine (dist_triangle _ t _).trans (add_le_add ?_ ((l₁.copies C).trans q₁))
    rw [dist_comm]
    exact (l₂.copies C).trans q₂
  change rms (fun p => dist (w.I p y₁) t / R) ≤ _
  rw [add_comm _ (√err)]
  refine le_trans ?_ ((rms_add f (fun p => g p + 2*b)).trans
    (add_le_add hf ((rms_add g _).trans (add_le_add hg (rms_const (by positivity)).le))))
  refine rms_mono (fun _ => by positivity) (fun p => ?_)
  unfold f g
  rw [← l₁.isometry.dist_eq, ← l₂.isometry.dist_eq (w.I p y₂) t]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add le_rfl loop))
  rw [← add_div, ← add_div, ← add_assoc]
  exact div_le_div_of_nonneg_right (dist_triangle4 ..) hR.le

private theorem snapshot [Mask.Full c.m]
    (hS : 0 < S) (hT : S ≤ T) (hR : 0 < R) (hμ : 0 < μ) (hL : 0 < L)
    (hc : Batch.Cheap F.W.toPace w.all) (hn : Tendsto w.N F.b.U atTop)
    (lim : Tendsto (fun i => F.b.t i * w.m i / R) F.b.U (𝓝 μ))
    (lim' : Tendsto (fun i => F.b.t i * (w.m i - (1:ℝ)) / R) F.b.U (𝓝 μ))
    (g : DiskInput S L R G D) (pad : GustPad S L R G D) :
    Snapshots w S T L R μ G := by
  have hs : radius S < Real.exp (-4*S/5) := Real.exp_lt_exp.mpr (by linarith)
  have ht : radius T < Real.exp (-4*S/5) := Real.exp_lt_exp.mpr (by linarith)
  refine ⟨⟨g.slice hs, g.slice ht⟩, Board.exists_capture (g.slice hs) hc,
    Board.exists_capture (g.slice ht) hc, ?_⟩
  intro r hr hr' τ₁ τ₂ y₁ y₂ h₁ h₂ u v b₁ b f
  have hu : 0 < u := sub_pos.mpr hr'
  have uv : u ≤ v := by unfold u v; gcongr
  have hv := hu.trans_le uv
  have le : b₁ * R ≤ b * R := by unfold b₁ b; gcongr
  have hb : 0 ≤ b := (mul_pos hμ hv).le
  have open_lens {d} (hd : 0 < d) (τ) :
      ∃ B : Point w s X → Point w s X, Bright (ringPoint d τ) (μ*d*R) B := by
    apply focus hd.le (fun _ => norm_clipPoint _) (by positivity)
    refine ((lim'.mul_const d).mul_const R).congr (fun _ => ?_)
    field_simp
  obtain ⟨B₁,l₁⟩ := open_lens hu τ₁
  obtain ⟨B₂,l₂⟩ := open_lens hv τ₂
  refine ⟨_,_,l₁.toLens,l₂.toLens,?_⟩
  intro x₁ x₂
  have j₁ := l₁.visible le g hc hn hs h₁
  have j₂ := l₂.visible le_rfl g hc hn ht h₂
  have gaps := Visible.gaps hL hR hu hμ j₁ j₂ fun p k => by
    rw [w.rack_vol]
    exact Board.meet_floor pad hc hr hr' (hr'.trans_le hT) h₁ h₂ l₁.toLens l₂.toLens
      (k.tail le_rfl hμ hR lim) (k.tail uv hμ hR lim)
  have sqb := Visible.square hL hR hb j₁ j₂ gaps
  refine ⟨gaps,sqb,(telescope l₁.toLens l₂.toLens hR hb le le_rfl sqb (G 0)).trans_eq ?_⟩
  simp_rw [div_pow]
  rw [integral_div, ← (h₂.values (g.slice ht) hc hn).2, ← div_pow, Real.sqrt_sq (by positivity)]

end CircleBounds

public theorem CircleBounds.of_prerequisites [Whole.Sidecar] : CircleBounds := by
  intro _ ι F c _ axes s X w k S T L R H θ hk hS hT hL hR hH hθ hw
  obtain ⟨hc,μ,lim,lim',lo,hi,len⟩ := calibrate c hR hw
  have hn := hw.tendsto hS hR hH
    (tendsto_nhdsWithin_iff.mpr ⟨F.b.t_zero,.of_forall F.b.t_pos⟩)
  exact ⟨hc,μ,lim,lim',lo,hi,len,fun _ _ g => CircleBounds.snapshot hS hT hR
    ((div_pos hθ hk).trans_le lo) hL hc hn lim lim' g (g.approx axes (by positivity))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
