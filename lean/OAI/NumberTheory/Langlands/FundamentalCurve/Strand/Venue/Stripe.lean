module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Snip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Stencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Swatch

/-! Recovery of cell-localized indicators. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter _root_.Topology

variable [SlopeTensor B.R] [Grid L] {V E : Set L.Pt}

lemma Funded.reaches (F : D.Funded) (c : Cell V)
    {s ε : ℝ} (hs : 0 < s) (he : 0 < ε) :
    ∃ f, D.Reaches f (flag V s) ∧ D.fray f (flag V s) < ε := by
  obtain ⟨d,hd,k⟩ := exists_between (div_pos he c.real_pos)
  obtain ⟨f,m,h⟩ := F.budget c hs hd
  have r : D.Reaches f (flag V s) := by
    intro x
    by_cases hx : x ∈ V
    · rw [flag,indicator_of_mem hx]
      exact (D.thread_le _ _ hs.le).antisymm
        ((le_div_iff₀' f.pos).mpr (h x (subset_closure hx)))
    · rw [flag,indicator_of_notMem hx,thread_zero]
  refine ⟨f,r,?_⟩
  rw [r.fray,flag,integral_indicator c.measurable,setIntegral_const,smul_eq_mul]
  linarith [(lt_div_iff₀ c.real_pos).mp k]

variable {r} (P : D.Ledger r) (F : D.Funded)
    (c : Cell V) (me : MeasurableSet E) (i : E ⊆ V)
    [B.Valid] [T.Valid] [HaveSpectrum]
include P F c me i

lemma Ledger.small_flag {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ g, D.fray g (flag E s) < δ * ((eta L).real V + 2) * s := by
  classical
  obtain ⟨W,A,J,a,mw,wv,wsmall,k⟩ := P.stencil c me i d
  filter_upwards [k,self_mem_nhdsWithin] with s h hs
  have hs : 0 < s := hs
  have ds := mul_pos d hs
  have v := flag_cone c.measurable c.finite hs.le
  have ve := flag_cone c.measurable c.finite ds.le
  have q := flag_cone me ((measure_mono i).trans_lt c.finite) hs.le
  have w := flag_cone mw ((measure_mono wv).trans_lt c.finite) hs.le
  have sel x : flag E s x = flag V s x ∨ flag E s x = 0 :=
    if hx : x ∈ E then .inl (by simp [flag,hx,i hx]) else .inr (indicator_of_notMem hx _)
  obtain ⟨f,reach,hf⟩ := F.reaches c hs ds
  obtain ⟨g,hg⟩ := P.snip (A := A) J.short.epic a v q sel reach
  have b : rollGap (eta L) (fun x => D.trace x J.quot (flag V s x) / A.rank) (flag E s) ≤
      (∫ x, flag V (δ*s) x ∂eta L) + (∫ x, flag W s x ∂eta L) := by
    rw [← integral_add ve.integrable w.integrable]
    refine integral_mono (((P.trace_integrable J.quot v).div_const A.rank).sub q.integrable).abs
      (ve.integrable.add w.integrable) ?_
    intro x
    simp only
    have lo u : 0 ≤ D.trace x J.quot u / A.rank := div_nonneg (D.trace_nonneg ..) a.le
    have hi u (hu : 0 ≤ u) : D.trace x J.quot u / A.rank ≤ u :=
      (div_le_iff₀' a).mpr (D.trace_limit_le (A := A) J.short.epic x hu)
    unfold flag
    by_cases hx : x ∈ V
    · simp only [indicator_of_mem hx]
      by_cases wx : x ∈ W
      · rw [indicator_of_mem wx,indicator,abs_le]
        split <;> constructor <;> linarith only [lo s,hi s hs.le,ds]
      rw [indicator_of_notMem wx,add_zero,abs_le]
      by_cases xe : x ∈ E
      · rw [indicator_of_mem xe]
        constructor <;> linarith only [hi s hs.le,h.1 x ⟨xe,wx⟩,ds]
      · rw [indicator_of_notMem xe,sub_zero]
        exact ⟨(neg_nonpos.mpr ds.le).trans (lo _), h.2 x ⟨⟨hx,xe⟩,wx⟩⟩
    · simp [hx,mt (@i x) hx,mt (@wv x) hx,(hi 0 le_rfl).antisymm (lo _)]
  refine ⟨g,hg.trans_lt (lt_of_lt_of_le (add_lt_add_of_lt_of_le hf b) ?_)⟩
  simp only [flag,integral_indicator mw,integral_indicator c.measurable,setIntegral_const,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right wsmall hs.le]

lemma Ledger.swatch_flag {t : ℝ} (ht : 0 ≤ t) : D.Swatch (flag E t) := by
  have e := (measure_mono i).trans_lt c.finite
  rcases ht.eq_or_lt with ht | ht
  · subst t
    have : flag E 0 = 0 := by ext x; by_cases h : x ∈ E <;> simp [flag,h]
    rw [this]
    exact Budgeted.swatch_zero D
  refine ⟨flag_cone me e ht.le, ?_⟩
  intro ε hε
  have pos := add_pos c.real_pos (by norm_num : (0:ℝ) < 2)
  obtain ⟨δ,d,k⟩ := exists_between (div_pos (div_pos hε ht) pos)
  have lim : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      ((eventually_gt_atTop 0).mono fun n hn => div_pos ht (Nat.cast_pos.mpr hn))⟩
  obtain ⟨n,⟨g,hg⟩,hn⟩ :=
    ((lim.eventually (P.small_flag F c me i d)).and (eventually_gt_atTop 0)).exists
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨f,hf⟩ := P.fray_nsmul (flag_cone me e (div_pos ht h).le) g n
  have : n • flag E (t / n) = flag E t := by
    ext x
    rw [Pi.smul_apply,nsmul_eq_mul]
    by_cases hx : x ∈ E <;> simp [flag,hx,mul_div_cancel₀ t h.ne']
  rw [this] at hf
  refine ⟨f,hf.trans_lt ((mul_lt_mul_of_pos_left hg h).trans ?_)⟩
  rw [mul_left_comm,mul_div_cancel₀ _ h.ne']
  exact (lt_div_iff₀ ht).mp ((lt_div_iff₀ pos).mp k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
