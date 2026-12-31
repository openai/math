module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.StrandAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Rim

/-! Trial endpoints on the axis. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Strand Watch Filter Topology Set WireSys.SubRightAct
open scoped ENNReal unitInterval

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

private abbrev Times := Ioo 0 (∞ : ℝ≥0∞)

private def d (p : L.Pt × Times) := p.2.val.toReal

private lemma pos (p : L.Pt × Times) : 0 < d p :=
  ENNReal.toReal_pos p.2.property.1.ne' p.2.property.2.ne

private def site : L.Pt × Times → Point L.H × ℝ≥0∞ :=
  Prod.map Pt.toPoint Subtype.val

private lemma dense (hd : DenseRange (Pt.toPoint (D := L.D))) :
    IsDenseInducing (site (L := L)) := by
  have first : IsDenseInducing (Pt.toPoint (D := L.D)) :=
    ⟨Pt.embedding.isInducing, hd⟩
  refine first.prodMap (Dense.isDenseInducing_val ?_)
  intro t
  rw [Times, closure_Ioo (show (0 : ℝ≥0∞) ≠ ∞ from bot_ne_top)]
  exact ⟨bot_le, le_top⟩

private lemma cases_site (w : Point L.H × ℝ≥0∞) :
    (∃ p, site p = w) ∨ ∃ z, Boundary w.1 w.2 z := by
  rcases w with ⟨x, t⟩
  by_cases g : x.IsGeneric
  · rw [Point.isGeneric_iff.mp g]
    exact Or.inr ⟨_, .generic _⟩
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inr ⟨_, .short _⟩
  rcases eq_or_ne t ∞ with rfl | he
  · exact Or.inr ⟨_, .long _⟩
  exact Or.inl ⟨(⟨x, g⟩, ⟨t, pos_iff_ne_zero.mpr ht, lt_top_iff_ne_top.mpr he⟩), rfl⟩

variable (D : Venue L)

private def scan (p : L.Pt × Times) : Shot L.H B.R where
  v := D.spot (D.base p.1)
  r := ⟨(realizer L).toTMap, (realizer L).rank_eq, D.eye p.1, 1, zero_lt_one⟩
  d := d p
  pos := pos p

private lemma duration (p) : (scan D p).duration = d p := one_mul _

private lemma boundary_rate {x t z} (h : Boundary x t z) {a : ℝ} (ha : 0 < a)
    (Y : L.H.C) :
    D.normalizedFull x Y (t * ENNReal.ofReal a) = z Y := by
  cases h with
  | short x =>
    rw [Venue.normalizedFull, zero_mul]
    by_cases g : x.IsGeneric
    · exact (dite_eq_right (not_not.mpr g)).trans (g Y).symm
    · rw [dite_eq_left g, Venue.normalized, ite_eq_right (show (0 : ℝ≥0∞) ≠ ∞ from bot_ne_top), ite_eq_left rfl]
  | long x =>
    rw [Venue.normalizedFull, ENNReal.top_mul (ENNReal.ofReal_pos.mpr ha).ne']
    split
    · rw [Venue.normalized, ite_eq_left rfl]
      rfl
    · rfl
  | generic t =>
    rw [Venue.normalizedFull, dite_eq_right (not_not.mpr Point.isGeneric_generic)]
    rfl

private lemma target [TraceKit B.R] (ok : D.Endpoints) {x t z} (h : Boundary x t z) :
    Aim (comap site (𝓝 (x, t))) (scan D) z := by
  intro a ha Y
  rcases ha.eq_or_lt with rfl | a_pos
  · simp_rw [Rate, Shot.trace, mul_zero, TraceKit.trace_of_nonpos _ _ le_rfl, zero_div, zero_mul]
    exact tendsto_const_nhds
  have ct : Continuous fun w : Point L.H × ℝ≥0∞ =>
      D.normalizedFull w.1 Y (w.2 * ENNReal.ofReal a) :=
    (ok.normalized Y).comp (continuous_fst.prodMk
      ((ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp continuous_snd))
  rw [← boundary_rate D h a_pos Y]
  refine (((ct.tendsto (x, t)).comp (f := site) tendsto_comap).const_mul a).congr ?_
  intro p
  change a * D.normalizedFull p.1.toPoint Y (p.2.val * ENNReal.ofReal a) = _
  have e : p.2.val * ENNReal.ofReal a = ENNReal.ofReal (d p * a) := by
    rw [ENNReal.ofReal_mul (pos p).le, d, ENNReal.ofReal_toReal p.2.property.2.ne]
  have hd := mul_pos (pos p) a_pos
  rw [e, Venue.normalizedFull, dite_eq_left p.1.ng, Venue.normalized,
    ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right (ENNReal.ofReal_pos.mpr hd).ne',
    ENNReal.toReal_ofReal hd.le]
  dsimp only
  rw [Shot.trace, duration, div_mul_eq_div_div, mul_div_cancel₀ _ a_pos.ne']
  rfl

variable {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}
  (F : AF C L.H.B) (t : PPTrial V J X)

private lemma scan_obs (p) (y) (μ) :
    (scan D p).obs F t y μ =
      D.trialLen p.1 (d p) F t (fun i => y _ i) (fun j => d p * μ j) / d p := by
  rw [Shot.obs, duration, Reader.play]
  have : (scan D p).r.c = 1 := rfl
  simp_rw [this, one_mul]
  rfl

private lemma continuous_scan (ok : D.TrialLaws) (y μ) :
    Continuous fun p => (scan D p).obs F t y μ := by
  simp_rw [scan_obs]
  have cd : Continuous (d (L := L)) := continuous_iff_continuousAt.mpr fun p =>
    (ENNReal.continuousAt_toReal p.2.property.2.ne).comp
      (x := p) (f := fun p : L.Pt × Times => p.2.val)
      (continuous_subtype_val.comp continuous_snd).continuousAt
  exact ((ok.continuous_trialLen F t).comp (continuous_fst.prodMk
    (cd.prodMk (continuous_const.prodMk (continuous_pi fun j => cd.mul continuous_const))))).div
      cd (fun p => (pos p).ne')

public theorem finish [RankQuotients.{0}] [ChamberGrade] [EvalRank] [RangeAPI]
    [TraceKit B.R] [∀ v : B.R.Place, v.canSpec.Good] [L.H.IsDense] [Finite J]
    (hd : DenseRange (Pt.toPoint (D := L.D)))
    (ok : D.Endpoints) (law : D.TrialLaws) :
    Nonempty (Reply D F t) := by
  obtain ⟨r⟩ := rim (dense hd) (scan D) (fun w =>
      (cases_site w).imp_right (fun h => h.imp (fun _ k => target D ok k)))
    F t (continuous_scan D F t law)
  refine ⟨{
    curve := r.curve
    continuous := r.continuous
    fee := fun x y c => r.curve ((x, 0), y, binary c)
    prices := prices_of_dense F t _ (fun _ =>
        r.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk
          (continuous_snd.prodMk continuous_const)))
      (fun P => r.binary_eq P (target D ok (.short _)))
    boundary := fun h => r.boundary (target D ok h) (target D ok (.short _))
    length := ?_
  }⟩
  intro x b hb y μ
  let p : L.Pt × Times :=
    (x, ⟨.ofReal b, ENNReal.ofReal_pos.mpr hb, ENNReal.ofReal_lt_top⟩)
  change r.curve (site p, y, μ) = _
  rw [r.length, scan_obs, show d p = b from ENNReal.toReal_ofReal hb.le]

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
