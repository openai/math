module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Probe
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Zoom
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Dot
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Putting the pieces together

In a box (Bench):

* low meshes admit a mixer, via the rectangle argument with
  exploration probes; catches edges toward any high.
  To boost: use all active places that allow slab injection across
  the entire low side. By separation this includes all places that
  can see a high mesh.
* hence, given regular high labels, edges already detect from
  the low side. (Only need low cut.)
* whenever a high side detects (e.g. by those edges), so does its
  core, and it has a mixer. It receives edges from low partners
  assuming the stronger fit and both cuts. Hence for regular low
  labels edges also detect.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Real Finset

variable {V A G L ι κ : Type}

namespace Scale

structure Left (s : Scale) (Q : Meshed L ι) : Prop extends detail : s.Detail Q where
  low : s.Low Q.toSide

structure Right (s : Scale) (U : Meshed L ι) : Prop extends detail : s.Detail U where
  high : s.High U.toSide

variable {s : Scale} (h : s.Valid) {Q : Meshed L ι}
include h

lemma Valid.left (c : s.LowChart Q) : s.Left Q :=
  ⟨h.detail c.quality c.low.toGood c.low.lo c.low.hi, c.low⟩

lemma Valid.right (c : s.HighChart Q) : s.Right Q :=
  ⟨h.detail c.quality c.high.toGood c.high.lo c.high.hi, c.high⟩

lemma Valid.trim_price : 4 * s.trim * s.vol ≤ s.price := by
  growth unfold [price, trim] [h.vol_pos, h.large_1000, h.τ_pos]

lemma Valid.price_le : s.price ≤ s.ε * s.vol := by
  linarith only [h.price_pos, h.price_final]

end Scale

open Classical in
def Route.boost (P : Route V L) (Q : Side L) (v : V) : ℝ :=
  if Q.I.span ≤ P.logP v then P.taps v else 0

variable [Fintype V] [Fintype A] {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L) (anchor : V) (Reg : Finset L → Prop) (x : A → ℝ) (a : V → ℝ)

structure Bench : Prop extends platform : Platform D W lab P anchor Reg where
  width_eq : width x = P.H
  degree_eq : W.degree a = P.d

variable {D W lab P anchor Reg x a}
variable {Q : Meshed L ι} {U : Meshed L κ}

omit [Fintype A] in
lemma Bright.relax [Fintype ι] [Fintype κ] {δ δ' e e'}
    (b : Bright D W lab P x a Q U δ e) (h : δ ≤ δ') (h' : e ≤ e') :
    Bright D W lab P x a Q U δ' e' :=
  ⟨b.total.trans (add_le_add le_rfl h'), (sub_le_sub_left h _).trans b.detect⟩

namespace Bench

variable (h : Bench D W lab P anchor Reg x a)
include h

lemma width_nonneg : 0 ≤ width x := by rw [h.width_eq]; exact h.H_pos.le

lemma degree_nonneg : 0 ≤ W.degree a := by rw [h.degree_eq]; exact h.d_pos.le

lemma volume : (len C).sb (⊤ : Sb (D.box x a)) = P.vol := by
  rw [Length.sb_top, h.diagram.len_box h.width_nonneg, max_eq_left h.degree_nonneg,
    h.width_eq, h.degree_eq]
  rfl

lemma volume_ge (y : Sb (D.box x a)) : rk y ≤ P.vol :=
  (rk_mono le_top).trans h.volume.le

lemma scene (u : P.Right U) : HighScene D W lab P anchor x a U :=
  ⟨h.stage, h.width_eq, h.degree_eq, u.high, u.neat⟩

lemma boost (S : Side L) : Affordable W P.R (P.boost S) := by
  apply h.taps.of_le h.pos
  · intro v
    rw [Pi.zero_apply, Route.boost]
    split
    · exact P.taps_nonneg v
    exact le_rfl
  · intro v
    rw [Route.boost]
    split
    · exact le_rfl
    exact P.taps_nonneg v

variable [Finite L]

lemma contact' (l : P.Soft Q.toSide) (q : P.Detail Q) (u : P.Right U) :
    Contact D W x lab P Q U :=
  ⟨⟨h.toGood, q.good, u.good, Route.factor_pos_of_ord h.toGood l.toGood l.ord u.high⟩,
    h.routed, h.diagram, h.width_nonneg, by linarith only [h.span, h.η_sixteenth],
    q.resolution, u.resolution⟩

lemma contact (q : P.Left Q) (u : P.Right U) : Contact D W x lab P Q U :=
  h.contact' (q.low.soft h.toValid) q.detail u

variable [Finite G] [Nonempty G]

/-! ### Low mixer -/

lemma boost_inject [Fintype ι] (q : P.Left Q) (v) (hb : 0 < P.boost Q.toSide v) :
    SlabInject D W x (Q.lowOrd P.d) univ (mask lab Q) v := by
  rw [Route.boost] at hb
  split at hb
  case isFalse => exact (lt_irrefl _ hb).elim
  rename_i hs
  have hv : v ∈ P.active := by
    by_contra hn
    exact hb.ne (Route.taps_away hn).symm
  have hw := q.lowOrd_pos h.d_pos
  refine q.inject h.toUniformLabels h.diagram h.span h.width_nonneg hw.le (h.ordinary hv)
    ?_ ?_ ((q.patch _).mono (hs.trans (h.logs v hv).le))
  · rw [← h.logs v hv]; exact h.logP_pos v hv
  · rw [← h.logs v hv, h.width_eq]
    growth [hw, q.low.ord h.toValid, h.logP_le v hv, h.H_pos, h.Rτ_tiny, h.one, h.τ_pos]

lemma mix_left [Fintype ι] (q : P.Left Q) :
    Mixes (LowPiece D W x a lab P Q (P.boost Q.toSide)) rk
      (Q.lowMass P.vol) (16 * P.price) := by
  obtain ⟨s, b, hs, hb, hbs, cap, det⟩ :=
    h.probes h.width_eq h.degree_eq (q.low.soft h.toValid) q.detail
  have g := h.boost Q.toSide
  have ht := hs.triple hs g h.one
  apply Rectangle.mixes (b := b) (t := s + s + P.boost Q.toSide)
  refine {
    valid := h.diagram
    pos := h.pos
    width_nonneg := h.width_nonneg
    degree := h.degree_nonneg
    order := (q.lowOrd_pos h.d_pos).le
    short := fun i _ => q.short h.toUniformLabels h.span i
    aux := fun i _ => hb i
    boost := g.nonneg
    depths := fun i _ => add_le_add (add_le_add (hbs i) (hbs i)) le_rfl
    lower := by rw [q.sum_lowMass]; exact det
    fee := ?_
    interp := h.boost_inject q
    upper := fun S _ =>
      h.meter.low h.toValid q.low q.neat h.width_eq h.degree_eq ht S
    boosted := ?_ }
  · apply le_trans (sum_nonpos fun i _ => ?_) h.price_pos.le
    rw [h.mass_mask q.good]
    exact max_le (sub_nonpos.mpr (cap i)) le_rfl
  · intro S _
    simp_rw [h.mass_mask q.good]
    refine h.meter.low_boost h.toValid q.low q.neat h.width_eq ?_
      (g.degree_cap h.one (h.degree_eq.le.trans h.d_max)) ?_ ht S
    · rw [W.degree_sub]
      exact add_nonneg h.degree_nonneg (W.dot_nonneg h.pos g.nonneg)
    · rw [W.degree_sub, h.degree_eq]

omit [Nonempty G] in
lemma catch_left (q : P.Left Q) (u : P.Right U) :
    Catches D W x a lab P Q U (LowPiece D W x a lab P Q (P.boost Q.toSide)) := by
  apply (h.contact q u).catches
  intro z i v b
  have span := (q.low.soft h.toValid).gap h.toValid u.high
  have le := Seg.mem_mono (u.seg_le i) (b.sub_mem (q.seg_pos z).lo_mem)
  have hs : Q.I.span ≤ P.logP v := by linarith only [le.2, span, (q.seg_le z).1]
  rw [Route.boost, ite_eq_left hs]
  exact (h.contact q u).depth_le (h.cover_taps u.high q.hi le_rfl) z b.active

lemma bright_left [Fintype ι] [Fintype κ]
    (q : P.Left Q) (u : P.Right U) (cut : P.LowCut Q U) (reg : Reg U.S) :
    Bright D W lab P x a Q U (17 * P.price) P.price :=
  ((h.contact q u).bright_low
    (h.weather.low h.toGood (q.low.soft h.toValid) u.high reg)
    cut (h.catch_left q u) (h.mix_left q)).relax
    (by linarith only [h.price_rain]) h.price_rain

/-! ### High mixer -/

variable [Fintype κ]

lemma core_detect {κ' : Type} [Fintype κ'] {U' : Meshed L κ'}
    (high : P.High U.toSide) (m : U.Neat P.R) {t} (ht : Affordable W P.R t)
    {δ} (det :
      P.vol - δ ≤ rk (univ.sup (vertex D W x a lab (U.highOrd P.H) U t)))
    (u' : P.Right U') (he : U.toSide = U'.toSide) :
    P.vol - (δ + P.price) ≤ rk (core D W lab P anchor x a U') := by
  have scene : HighScene D W lab P anchor x a U :=
    ⟨h.stage, h.width_eq, h.degree_eq, high, m⟩
  rw [← scene.core_eq (h.scene u') he]
  have hs := scene.spill_core ht
  rw [gap_eq, sub_le_iff_le_add] at hs
  have hb := (det.trans (rk_mono le_sup_left)).trans hs
  linarith only [hb]

lemma core_regular [Fintype ι]
    (q : P.Left Q) (u : P.Right U) (cut : P.LowCut Q U) (reg : Reg U.S) :
    P.vol - (17 * P.price + P.price) ≤ rk (core D W lab P anchor x a U) := by
  refine h.core_detect u.high u.neat h.taps ?_ u rfl
  apply (h.bright_left q u cut reg).detect.trans
  apply rk_mono
  refine Finset.sup_le fun i _ => le_sup_of_le (mem_univ i.2) ?_
  exact (h.contact q u).edge_right (h.cover_taps u.high q.hi le_rfl) i.1 i.2

lemma mix_right (u : P.Right U)
    {δ} (hδ : 0 ≤ δ)
    (det : P.vol - δ ≤ rk (core D W lab P anchor x a U)) :
    Mixes (HighPiece D W x a lab P U P.taps P.trim) rk (U.highMass P.vol)
      (δ + 2 * P.price) := by
  have b := (h.scene u).burns h.τ_trim h.trim_le
    (u.resolution.mono (h.η_le.trans h.τ_trim)) det
  apply (b.relax (by linarith only [h.trim_price])).mixes
  intro S
  apply (h.meter.high h.toValid u.high u.neat h.width_eq h.degree_eq h.taps S).trans
  exact add_le_add le_rfl (by linarith only [h.price_pos, hδ])

omit [Nonempty G] [Fintype κ] in
lemma receive_right [Fintype ι] (q : P.Left Q) (u : P.Right U)
    (cut : P.LowCut Q U) (strong : P.Strong Q.toSide U.toSide) :
    Receives D W x a lab P Q U (HighPiece D W x a lab P U P.taps P.trim) :=
  (h.contact q u).receives q.low u.high strong cut (h.cover_taps u.high q.hi le_rfl)

lemma bright_right [Fintype ι]
    (q : P.Left Q) (u : P.Right U) (cut : P.LowCut Q U) (back : P.HighCut Q.toSide U)
    (reg : Reg Q.S) (strong : P.Strong Q.toSide U.toSide)
    {δ} (hδ : 0 ≤ δ)
    (det : P.vol - δ ≤ rk (core D W lab P anchor x a U)) :
    Bright D W lab P x a Q U (δ + 3 * P.price) P.price :=
  ((h.contact q u).bright_high
    (h.weather.high h.toGood q.low u.high reg)
    cut back (h.receive_right q u cut strong) (h.mix_right u hδ det)).relax
    (by linarith only [h.price_rain]) h.price_rain

end Bench

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
# Incidence law

Assemble `Works` from a Platform. Also a thin variant: given
the tiny version of RR and a sufficiently dense low label set,
we have the estimates required in Zoom even for soft low side.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr Finset

variable {V A G L ι κ : Type}
variable [Fintype V] [Fintype A] [Fintype ι] [Fintype κ] [Finite L]
variable {C : Ac} [Abel C] [Measured C]
variable {D : Diagram C V A G} {W : World V A G}
variable {lab : G → L} {P : Route V L} {anchor : V} {Reg : Finset L → Prop}

namespace Bench

variable {x : A → ℝ} {a t b : V → ℝ}
variable {Q : Meshed L ι} {U : Meshed L κ}
variable (h : Bench D W lab P anchor Reg x a)
include h

/-! ### Margins and squares -/

omit [Fintype ι] in
lemma margins'
    (r : P.High U.toSide) (u : U.Neat P.R)
    (hb : Affordable W P.R b)
    {e} (he : P.price ≤ e)
    (left : ∀ S, rk (S.sup (vertex D W x a lab (Q.lowOrd P.d) Q t)) ≤
      ∑ z ∈ S, Q.lowMass P.vol z + P.price) :
    Margins D W lab P x a t b Q U e where
  left S := (left S).trans (add_le_add le_rfl he)
  right S := (h.meter.high h.toValid r u h.width_eq h.degree_eq hb S).trans
    (add_le_add le_rfl he)
  age hr := (h.meter.age h.toValid r u h.width_eq h.degree_eq hb hr).trans
    (add_le_add le_rfl he)

lemma margins
    (l : P.Low Q.toSide) (r : P.High U.toSide)
    (q : Q.Neat P.R) (u : U.Neat P.R)
    (ht : Affordable W P.R t) (hb : Affordable W P.R b)
    {e} (he : P.price ≤ e) :
    Margins D W lab P x a t b Q U e :=
  h.margins' r u hb he
    (h.meter.low h.toValid l q h.width_eq h.degree_eq (ht.paid h.one))

variable [Finite G] [Nonempty G]

lemma coarse_growing
    (l : P.Low Q.toSide) (r : P.High U.toSide)
    (q : Q.Quality P.R (1 / 16)) (u : U.Quality P.R (1 / 16))
    (ht : Affordable W P.R t) (ht' : P.Covers Q.toSide U.toSide t)
    (hb : Affordable W P.R b) (hb' : P.Covers Q.toSide U.toSide b)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (either : Reg U.S ∨ (Reg Q.S ∧ P.Strong Q.toSide U.toSide ∧
      P.vol - δ ≤ rk (univ.sup (vertex D W x a lab (U.highOrd P.H) U b)))) :
    GrowingSquare D W lab P x a t b Q U (P.ε * P.vol + δ) := by
  obtain ⟨B, q', u', cut, back, ⟨_, f⟩, ⟨_, g⟩⟩ := h.upgrade l r q u
  have qn := q.neat l.toGood l.lo l.hi
  have un := u.neat r.toGood r.lo r.hi
  have L' : P.Left (B.low Q.toSide) := ⟨q', l⟩
  have R' : P.Right (B.high U.toSide) := ⟨u', r⟩
  have bright :
      Bright D W lab P x a (B.low Q.toSide) (B.high U.toSide)
        (δ + 17 * P.price) P.price := by
    rcases either with reg | ⟨reg, strong, det⟩
    · exact (h.bright_left L' R' cut reg).relax (le_add_of_nonneg_left hδ) le_rfl
    · exact (h.bright_right L' R' cut back reg strong
        (add_nonneg hδ h.price_pos.le)
        (h.core_detect r un hb det R' rfl)).relax (by linarith only [h.price_pos]) le_rfl
  refine GrowingSquare.coarsen ?_ h.diagram h.width_nonneg f g
    (qn.short h.toUniformLabels h.span)
    (un.short h.toUniformLabels h.span)
    (l.lowOrd_pos h.d_pos).le (r.highOrd_pos h.H_pos).le
    (h.margins l r qn un ht hb (le_add_of_le_of_nonneg h.price_le hδ))
  apply (h.contact L' R').growing h.volume cut ht.nonneg ht' hb'
    (h.margins L'.low R'.high q'.neat u'.neat ht hb le_rfl) bright
  have hr : Q.lowOrd P.d / U.highOrd P.H ≤ 4 * P.trim :=
    (r.ratio h.toValid (l.ord h.toValid)).trans (by
      rw [Scale.trim]; linarith only [mul_pos h.R_pos h.τ_pos])
  have hv := (mul_le_mul_of_nonneg_right hr h.vol_pos.le).trans h.trim_price
  change _ + Q.lowOrd P.d / U.highOrd P.H * P.vol ≤ _
  linarith only [hv, h.price_final, h.price_pos]

/-! ### Incidence law -/

theorem law
    (ht : Affordable W P.R t) (ht' : P.taps ≤ t)
    (hb : Affordable W P.R b) (hb' : P.taps ≤ b) :
    IncidenceLaw P (len C).sb (atlas D W lab P x a t b) Reg where
  square l r reg cut := by
    have q := h.left l
    have u := h.right r
    exact (h.contact q u).square h.volume ht.nonneg
      (h.cover_taps u.high q.hi ht') (h.cover_taps u.high q.hi hb')
      (h.margins q.low u.high q.neat u.neat ht hb le_rfl)
      (h.bright_left q u cut reg) (by linarith only [h.price_pos, h.price_final])
  mixer_low {ι _ Q} l := by
    have q := h.left l
    have m := (h.mix_left q).relax (ε := P.ε * P.vol)
      (by linarith only [h.price_pos, h.price_final])
    refine ⟨m.mixer (P.lowColor Q), ?_⟩
    intro κ _ U r _
    have u := h.right r
    exact (h.contact q u).compatible_low (h.catch_left q u) m
  mixer_high {κ _ U} r reg := by
    have u := h.right r
    by_cases det : P.vol - (17 * P.price + P.price) ≤ rk (core D W lab P anchor x a U)
    · have m := (h.mix_right u (by linarith only [h.price_pos]) det).relax (ε := P.ε * P.vol)
        (by linarith only [h.price_pos, h.price_final])
      refine ⟨m.mixer (P.highColor U), ?_⟩
      intro ι _ Q l cut back strong J k hk
      have q := h.left l
      exact (h.contact q u).compatible_high (h.receive_right q u cut strong) m back hk
    · -- Then no partner (with low cut) exists.
      refine ⟨Mixer.emptyOnly (len C).isRank.bot
        (fun i => (u.highMass_pos h.vol_pos i).le)
        (mul_nonneg h.ε_pos.le h.vol_pos.le), ?_⟩
      intro ι _ Q l cut
      exact (det (h.core_regular (h.left l) u cut reg)).elim
  coarse l r reg q u := by
    have g := h.coarse_growing l r q u
      ht (h.cover_taps r l.hi ht') hb (h.cover_taps r l.hi hb') le_rfl (Or.inl reg)
    rw [add_zero] at g
    exact g.coarseSquare

/-! ### Zoom -/

theorem scope (tiny : Meter D W lab P.R Meter.tiny)
    (ha : a ≤ 0)
    (l : P.Soft Q.toSide) (q : P.Detail Q) (density : 1 / P.R ≤ Q.density)
    (u : P.Right U) (cut : P.LowCut Q U) (reg : Reg U.S) :
    Zoom.Scope D W lab P x a Q U where
  contact := h.contact' l q u
  volume := h.volume
  nonpos := ha
  taps := h.taps.nonneg
  covers := h.cover_taps u.high l.hi le_rfl
  margins := h.margins' u.high u.neat h.taps h.price_le
    (tiny.tiny_low h.toValid l q.neat density h.width_eq
      h.degree_nonneg (by linarith only [h.degree_eq, h.d_pos]) (h.taps.paid h.one))
  weight := ((h.contact' l q u).low_bounds
    (h.weather.low h.toGood l u.high reg) cut).1.trans
      (add_le_add le_rfl (h.price_rain.trans h.price_le))
  double := by
    obtain ⟨s, c, hs, _, hcs, _, det⟩ := h.probes h.width_eq h.degree_eq l q
    refine ⟨P.taps + s, le_add_of_nonneg_right hs.nonneg, ?_, ?_⟩
    · apply (sub_le_sub_left h.price_le _).trans (det.trans ?_)
      apply rk_mono
      exact sup_mono_fun fun z _ => h.diagram.row_depth h.width_nonneg
        (le_add_of_nonneg_of_le h.taps.nonneg (hcs z))
    · have hm : Affordable W P.R (-a) := by
        refine ⟨neg_nonneg.mpr ha, ?_⟩
        rw [W.dot_neg, ← World.degree, h.degree_eq]
        exact h.d_max.trans (Real.exp_le_exp.mpr (by linarith only [h.one]))
      have hd : W.degree (a + a) = 2 * P.d := by
        rw [W.degree_add, sub_eq_add_neg, ← World.degree, h.degree_eq, two_mul]
      rw [sub_eq_add_neg]
      apply (tiny.tiny_low h.toValid l q.neat density h.width_eq
        (by linarith only [hd, h.d_pos]) hd.le
        (h.taps.triple hs hm h.one) univ).trans
      rw [q.sum_lowMass]
      exact add_le_add le_rfl h.price_le

end Bench

theorem Platform.works [Finite G] [Nonempty G] (h : Platform D W lab P anchor Reg) :
    Works D W lab P Reg where
  toRegular := h.weather.regular h.ranged
  routed := h.routed
  upper := h.meter.upper h.one
  taps := h.taps
  incidence hx ha := (Bench.mk h hx ha).law
  sparse hx ha := by
    intro _ _ _ _ _ _ l r reg q u strong _ _ ht ht' hb hb' _ det
    have bench := Bench.mk h hx ha
    exact bench.coarse_growing l r q u ht ht' hb hb'
      (sub_le_self_iff _ |>.mp (det.trans (bench.volume_ge _)))
      (.inr ⟨reg, strong, det⟩)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
