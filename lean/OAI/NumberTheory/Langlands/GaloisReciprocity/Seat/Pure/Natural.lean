module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SlopeAPI.Slope
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Extend

/-!
# Transport under integral maps

Response respects fitting and external cylinder sandwich. To see
the latter, pass to actual subbundle or quotient in the right
tensor factor and apply functoriality there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open CategoryTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} [Compatible R]
variable {S : Seat R K} {P : S.Peeler} {C : R.Bundle}
variable {A A' L : Profile K.G} {B : S.Ink C}
variable {D N : R.Bundle} {X : S.Ink D}
variable {t w v : ℝ}

open scoped RankMetric

/-- One concrete witness that residue projections converge, at v.
This lets us discuss transport through intermediate cylinders with
no need to change the drive coefficient in all hypotheses. -/
def Arrives (B : S.Ink C) (L : Profile K.G) (t : ℝ) (x : S.Ecut C v) : Prop :=
  ∀ p ∈ S.t.uses, Tendsto (fun w => S.rad C p v w (residue B L t w)) atTop (𝓝 x)

theorem Watch.arrives (h : Watch P A B L) (t : ℝ) (hv : L.mass < v) :
    Arrives B L t (S.react C B L t v) := fun _ => h.converges t hv

/-- Integral arrow sends the first cut into the second
(in primal order). -/
def Sends (f : Mor C.gen D.gen) (x : S.Ecut C w) (y : S.Ecut D w) : Prop :=
  (_ ◁ₐ f).push x.ofDual ≤ y.ofDual

variable {f : Mor C.gen D.gen}

theorem Sends.residue (hf : C.Integral D f) (hx : Sends f (B w) (X w))
    (L : Profile K.G) (t : ℝ) :
    Sends f (Pure.residue B L t w) (Pure.residue X L t w) := by
  change (_ ◁ₐ f).push (level B w t ⊔ (S.slot C w L).ofDual) ≤
    level X w t ⊔ (S.slot D w L).ofDual
  rw [Mor.push_sup, level_eq, level_eq]
  refine sup_le_sup (((S.t.T w).integral_aid.tensor hf).course hx t) ?_
  rw [slot, slot, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual, ← Sb.tensor_top,
    ← Sb.tensor_top, Sb.push_tensor, Mor.aid_push]
  exact Sb.tensor_mono le_rfl le_top

omit [Compatible R] in
theorem Sends.rad {x : S.Ecut C w} {y : S.Ecut D w}
    (h : Sends f x y) (p : Nat.Primes) (v : ℝ) :
    Sends f (S.rad C p v w x) (S.rad D p v w y) := by
  unfold Sends at *
  rw [Seat.rad, Seat.rad, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
    ← Mor.push_le_iff, ← Mor.seq_push]
  have e : (_ ◁ₐ f) ≫ₐ S.radixG D p v w = S.radixG C p v w ≫ₐ (_ ◁ₐ f) :=
    (wl_seq_wr _ _).trans (wr_seq_wl ..).symm
  rw [e, Mor.seq_push]
  exact (Mor.push_mono _ (Mor.push_le_iff.mpr le_rfl)).trans h

/-- Naturality of the limit. -/
theorem World.arrow (h : World S) (hf : C.Integral D f)
    (hs : ∀ᶠ w in atTop, Sends f (B w) (X w))
    {x : S.Ecut C v} {y : S.Ecut D v} (hx : Arrives B L t x) (hy : Arrives X L t y) :
    Sends f x y := by
  obtain ⟨p,hp⟩ := h.usable
  refine le_of_tendsto_of_tendsto
    (((Mor.continuous_push (_ ◁ₐ f)).tendsto _).comp (hx p hp)) (hy p hp) ?_
  filter_upwards [hs] with w hw
  exact (hw.residue hf L t).rad p v

theorem Watch.congr (h : Watch P A B L) (k : Watch P A' X L)
    {i : IsoA C.gen D.gen} (hi : C.Fits D i)
    (hs : ∀ᶠ w in atTop, S.isoCut C D i w (B w) = X w) (t : ℝ) (hv : L.mass < v) :
    S.isoCut C D i v (S.react C B L t v) = S.react D X L t v := by
  refine le_antisymm ?_ (h.arrow hi.hom (hs.mono fun _ hw => hw.ge)
    (h.arrives t hv) (k.arrives t hv))
  rw [← S.isoCut_le_isoCut _ _ i.symm, S.isoCut_symm]
  refine h.arrow hi.inv ?_ (k.arrives t hv) (h.arrives t hv)
  filter_upwards [hs] with w hw
  rw [← hw]
  exact (S.isoCut_symm ..).ge

/-! ### Neutral cylinder -/

omit [Compatible R] in
private theorem continuous_cyl :
    Continuous (S.cylCut C N v) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨N.rank,R.rank_nonneg _⟩) ?_).continuous
  intro x y
  change _ ≤ N.rank * _
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq,
    ← cylCut_inf, ← cylCut_sup, rk_cylCut, rk_cylCut, ← sub_mul, mul_comm]

private theorem course_tensor (hn : N.Neutral) {x : C.Cut} (hx : C.degree.Paid x) (t : ℝ) :
    (C.tensor N).degree.course (x.tensor ⊤) t = (C.degree.course x t).tensor ⊤ := by
  let D := C.degree
  let E := (C.tensor N).degree
  have hu : N.degree.upside ⊥ ⊤ 0 = 0 := upside_early hn _ le_rfl
  have hd : N.degree.downside ⊥ ⊤ 0 = 0 := by
    rw [Degree.downside_eq_upside, hu, Degree.gain_bot, Degree.gain, Bundle.degree_apply,
      Bundle.d_top, hn.deg, EReal.toReal_coe, zero_mul, add_zero, sub_zero]
  have paid (s : ℝ) : E.Paid ((D.course x s).tensor ⊤) :=
    Bundle.paid_tensor (D.course_paid x s) N.degree.paid_top
  have le (s : ℝ) := Sb.tensor_mono (D.course_le x s) (le_refl (⊤ : N.Cut))
  refine eq_of_le_of_rk_ge ?_ ?_
  · apply E.course_le_ceiling t (paid t) (le t) le_rfl
    have h := Bundle.upside_rect (D.course_paid x t) hx N.degree.paid_top (D.course_le x t) t 0
    rw [hu, mul_zero, add_zero, add_zero] at h
    exact h.trans (mul_nonpos_of_nonneg_of_nonpos (rk_nonneg _) (D.course_upside x t))
  · rw [Sb.rk_tensor]
    apply le_of_tendsto ((D.tendsto_course_rk x t).mul_const _)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← Sb.rk_tensor]
    apply rk_mono
    apply E.floor_le_course (paid s) (le s) hs
    have h := Bundle.downside_tensor (D.course_paid x s) N.degree.paid_top s 0
    rw [hd, mul_zero, add_zero, add_zero] at h
    exact h.trans (mul_nonpos_of_nonneg_of_nonpos (rk_nonneg _) (D.course_downside x s))

theorem cyl_rise (hn : N.Neutral) (hx : Settled (B w)) (t : ℝ) :
    S.cylCut C N w (S.rise C B t w) = S.rise (C.tensor N) (S.cyl C N B) t w := by
  suffices (S.cylCut C N w (S.rise C B t w)).ofDual = level (S.cyl C N B) w t from this
  rw [level_eq, cyl, cylCut, cylCut, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual,
    show (S.rise C B t w).ofDual = _ from level_eq B w t, ← Sb.tensor_top, ← Sb.tensor_top,
    ← course_tensor hn hx.paid]
  exact (fits_assoc (S.t.T w) C N).course ..

theorem Watch.sleeve (h : Watch P A B L) (hn : N.Neutral) (t : ℝ) (hv : L.mass < v) :
    Arrives (S.cyl C N B) L t (S.cylCut C N v (S.react C B L t v)) := by
  intro p hp
  apply (((continuous_cyl).tendsto _).comp (h.converges t hv hp)).congr'
  filter_upwards [eventually_gt_atTop A.mass] with w hw
  rw [Function.comp_apply, ← rad_cylCut, residue, Pi.inf_apply, fill, cylCut_inf,
    cylCut_slot, cyl_rise hn (h.paid hw)]
  rfl

/-! ### External cylinder sandwich -/

/-- Right-column cut as an emitter cut. -/
abbrev post (S : Seat R K) (C : R.Bundle) (w : ℝ) (z : N.Cutᵒᵈ) : S.Ecut (C.tensor N) w :=
  S.st (C.tensor N) w (OrderDual.toDual ((tLeft C.gen).sub z.ofDual))

section
omit [Compatible R]

private theorem push_cyl (i : Mor D.gen N.gen) (x : S.Ecut C w) :
    (_ ◁ₐ C.gen ◁ₐ i).push (S.cylCut C D w x).ofDual =
      (tAssoc _ _ _).hom.push (x.ofDual.tensor i.range) := by
  rw [cylCut, OrderDual.ofDual_toDual, ← Mor.seq_push, ← tAssoc_nat, tMap_aid, Mor.seq_push,
    ← Sb.tensor_top, Sb.push_tensor, Mor.aid_push, Mor.push_top]

private theorem sends_in {i : Mor D.gen N.gen} {z : N.Cutᵒᵈ} (he : i.range = z.ofDual)
    (x : S.Ecut C w) (y : S.Ecut (C.tensor N) w) :
    Sends (C.gen ◁ₐ i) (S.cylCut C D w x) y ↔
      y ≤ S.cylCut C N w x ⊔ post S C w z := by
  rw [Sends, push_cyl, he, Sb.tensor_eq_inf, (tAssoc ..).hom_monic.push_inf]
  have e : (tAssoc (S.t.T w).gen C.gen N.gen).hom.push ((tLeft _).sub z.ofDual) =
      (post S C w z).ofDual := by
    rw [← Sb.top_tensor, ← Sb.top_tensor_top, Sb.assoc_push_tensor, Sb.top_tensor,
      Sb.top_tensor]
    rfl
  erw [e]
  rfl

private theorem sends_out {p : Mor N.gen D.gen} (hp : p.Epic)
    {z : N.Cutᵒᵈ} (he : p.ker = z.ofDual)
    (x : S.Ecut C w) (y : S.Ecut (C.tensor N) w) :
    Sends (C.gen ◁ₐ p) y (S.cylCut C D w x) ↔
      S.cylCut C N w x ⊓ post S C w z ≤ y := by
  have ec : (_ ◁ₐ C.gen ◁ₐ p).push (S.cylCut C N w x).ofDual = (S.cylCut C D w x).ofDual := by
    rw [push_cyl, hp.range, Sb.tensor_top]
    rfl
  have ek : (post S C w z).ofDual = (_ ◁ₐ C.gen ◁ₐ p).ker := by
    rw [post, st, OrderDual.ofDual_toDual, OrderDual.ofDual_toDual, ← he,
      (tLeft_exact _).sub_ker, (tLeft_exact _).sub_ker]
    rfl
  rw [Sends, Mor.push_le_iff, ← ec, Mor.pull_push, ← ek]
  rfl

private theorem split_neutral {i : Mor C.gen N.gen} {p : Mor N.gen D.gen}
    (h : C.SES N D i p) (hn : N.Neutral) (hi : N.Clear i.range) :
    C.Neutral ∧ D.Neutral := by
  have hc : C.deg = 0 := by
    rw [← EReal.coe_eq_zero, ← Bundle.d_top, ← h.d_push, Mor.push_top]
    exact hi
  have eq (x : D.Cut) : D.d x = N.d (p.pull x) := by
    rw [h.d_pull, hc, EReal.coe_zero, zero_add]
  have hd : D.deg = 0 := by
    rw [← EReal.coe_eq_zero, ← Bundle.d_top, eq, Mor.pull_top, Bundle.d_top,
      hn.deg, EReal.coe_zero]
  exact ⟨⟨hc, fun x => (h.d_push x).ge.trans (hn.nonpos _)⟩,
    ⟨hd, fun x => (eq x).le.trans (hn.nonpos _)⟩⟩

private theorem split_exists (hn : N.Neutral) {z : N.Cutᵒᵈ} (hz : N.Clear z.ofDual) :
    ∃ (C D : R.Bundle) (i : Mor C.gen N.gen) (p : Mor N.gen D.gen),
      C.SES N D i p ∧ i.range = z.ofDual ∧ p.ker = z.ofDual ∧ C.Neutral ∧ D.Neutral := by
  have hr : N.Rational z.ofDual := Bundle.d_ne_bot.mp (fun hk =>
    EReal.zero_ne_bot ((show N.d z.ofDual = 0 from hz).symm.trans hk))
  exact ⟨_, _, _, _, hr.ses, Sb.range_incl _, Sb.ker_proj _,
    split_neutral hr.ses hn (by rw [Sb.range_incl]; exact hz)⟩

end

theorem Watch.sandwich (h : Watch P A B L) {Y : S.Ink (C.tensor N)}
    (hn : N.Neutral) (k : Watch P A' Y L) {z : N.Cutᵒᵈ} (hz : N.Clear z.ofDual) :
    let f := S.cylCut C N
    let g w := post S C w z
    ((∀ᶠ w in atTop, f w (B w) ⊓ g w ≤ Y w) →
      ∀ t w, L.mass < w →
        f w (S.react C B L t w) ⊓ g w ≤ S.react (C.tensor N) Y L t w) ∧
    ((∀ᶠ w in atTop, Y w ≤ f w (B w) ⊔ g w) →
      ∀ t w, L.mass < w →
        S.react (C.tensor N) Y L t w ≤ f w (S.react C B L t w) ⊔ g w) := by
  obtain ⟨J,Q,i,p,s,hi,hp,hJ,hQ⟩ := split_exists hn hz
  constructor
  · intro hr t w hw
    exact (sends_out s.short.epic hp _ _).mp (h.arrow (C.integral_aid.tensor s.integral_out)
      (hr.mono fun _ he => (sends_out s.short.epic hp _ _).mpr he)
      (k.arrives t hw) (h.sleeve hQ t hw))
  · intro hr t w hw
    exact (sends_in hi _ _).mp (h.arrow (C.integral_aid.tensor s.integral_in)
      (hr.mono fun _ he => (sends_in hi _ _).mpr he)
      (h.sleeve hJ t hw) (k.arrives t hw))

/-! ### Putting it together -/

theorem Active.signal (h : Active P A B) : SignalLaw P C A B where
  reaction hl := (h.watch hl).reaction
  mono := h.front.mono
  left := h.front.left
  origin := h.front.origin
  late := h.front.late_rank
  mean := h.front.mean
  rise_fin _ t := settled_iff.mp (rise_paid _ _ t)
  potential_nonneg := h.potential_nonneg
  zero_potential := h.potential_zero
  test := h.test
  increment hl hy := (h.watch hl).increment (h.active hy)
  shift {A' B'} h' {F} hF hc hm t := by
    have hs : Slide P A B A' B' F := ⟨h, h.active h', hF, hc, hm⟩
    exact ⟨(hs.shift t).1, fun hl hl' _ => hs.react hl hl' t⟩
  congr hi _ _ h' _ hl hl' := fun he t _ =>
    (h.watch hl).congr ((h.active h').watch hl') hi he t
  sandwich _ hn _ _ h' _ hz _ hl hl' :=
    (h.watch hl).sandwich hn ((h.active h').watch hl') hz

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

/-! ### Input from the tape and lens APIs -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [Ambient R] {K : Sky} {S : Seat R K} [SlopeAPI]

private theorem slope (h : S.Fitted) {w : ℝ} (hw : 0 ≤ w) {A : Profile K.G} (ha : A.Jordan) :
    (S.t.T w).degree.upside ⊥ (S.l.kernel w A) A.moment ≤ 0 := by
  apply Degree.upside_le _ (Degree.paid_bot _) bot_le
  intro x hx _ hi
  rw [Degree.gain_bot, sub_zero]
  let C := R.unit
  have hc : C.Neutral := NeutralTensor.unit
  let y : S.Ecut C w := OrderDual.toDual (x.tensor ⊤)
  have hy : S.slot C w A ≤ y := by
    rw [slot, ← Sb.tensor_top]
    exact Sb.tensor_mono hi le_rfl
  have hp : Settled y := Bundle.paid_tensor hx C.degree.paid_top
  have hr : rk y = w * C.rank - rk y.ofDual :=
    (rk_dual y.ofDual).trans (congrArg (· - _) (h.rankET C hw))
  have k := SlopeAPI.bound h.toValid hc hw ha hy
  rw [hr, sub_sub_cancel, ← hp.coe, EReal.coe_le_coe_iff] at k
  have g := Bundle.gain_tensor hx C.degree.paid_top A.moment 0
  have hc₁ : C.degree.gain 0 ⊤ = 0 := by
    rw [Degree.gain, Bundle.degree_apply, Bundle.d_top, hc.deg,
      EReal.toReal_coe, zero_mul, add_zero]
  rw [add_zero, hc₁, mul_zero, add_zero, Sb.rk_top,
    show len R.G C.gen = 1 from R.rank_unit, one_mul] at g
  rw [← g]
  change (S.ET C w).degree.gain A.moment y.ofDual ≤ _
  rw [gain_eq, add_comm, ← sub_eq_add_neg, sub_nonpos]
  exact k

variable [HaveTapeRank] [RawAPI]

theorem world [Full R] [Trimmed R] (hs : S.Valid) : World S where
  toLaws := RawAPI.laws hs
  kernel := hs.fitted.kernel
  rank := hs.fitted.rank
  slope {A} ha _ hw := slope hs.fitted (A.mass_nonneg.trans hw.le) ha.1

theorem basic : DeficitAPI where
  nonneg hs := (world hs).deficit

theorem full : ResponseAPI where
  signal hs hp he h :=
    (Stage.active ⟨world hs,hp,he⟩ h).signal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Pure
