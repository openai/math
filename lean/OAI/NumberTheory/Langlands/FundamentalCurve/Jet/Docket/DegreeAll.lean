module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Degree at all thick widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Docket

variable [Ambient R] (h : Docket l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {f a b : Profile G} {port' : Port L}
variable {u v w k : ℝ} {p q : Nat.Primes}

local notation "S" => port.S t
local notation "T" w:arg => C.tensor (port.S t w)
local notation "F" => port.F l
local notation "D" w:arg f:arg => port.D l w f C
local notation "J" w:arg f:arg => jet l m port w f C Y
local notation "Γ" w:arg => KernelSource.sections (jetSource l) m w C Y

variable [Bundle.HaveQLoss R] [TotalKit R]

local notation "π" p:arg u:arg v:arg => C.obj ◁ₐ port.rad t p u v

theorem rad_denom (fu : port.Solid l u f) (hp : p ∈ t.uses) (huv : u ≤ v)
    (C : R.Bundle) :
    (C.tensor (S u)).QIso (C.tensor (S v)) (C.obj ◁ₐ port.rad t p u v) (port.D l u f C)
        (port.D l v f C) ∧
    (C.tensor (S v)).LossAt (P.place p) (C.obj ◁ₐ port.rad t p u v) (port.D l v f C) := by
  have d := h.slots.radIso fu.fits fu.regular hp huv
  exact ⟨d.tensor C, d.lossAt_tensor (h.loss port fu.toFirm fu.broad hp huv) C⟩

theorem rad_jet (hy : m.Core C Y) (fu : port.Solid l u f) (hp : p ∈ t.uses) (huv : u ≤ v)
    (hv : (T v).Rational (J v f)) :
    (T u).QIso (T v) (π p u v) (J u f) (J v f) ∧
    (T v).LossAt (P.place p) (π p u v) (J v f) := by
  have ep : ((T u).map (T v) (π p u v)).pull (J v f) = J u f := by
    rw [Bundle.map_tensor, Bundle.map_aid]
    exact (h.gen.lift fu.fits).rad hy hp huv
  obtain ⟨q,d⟩ := h.rad_denom fu hp huv C
  have hl := (h.gen.lift (fu.fits.up huv)).den_le hy
  have i : (T u).QIso (T v) (π p u v) (J u f) (J v f) :=
    ⟨ep ▸ hv.pull _ _, hv, ep, top_unique (q.range.ge.trans (sup_le_sup le_rfl hl))⟩
  exact ⟨i,q.lossAt_of_quot d i hl⟩

/-- Two coprime radices force the degree at the fourth corner. -/
theorem square (hy : m.Core C Y) (fu : port.Solid l u f)
    (huv : u ≤ v) (hvw : v ≤ w) (e : v-u = w-v)
    (pv : Paid l m port v f C Y) (pw : Paid l m port w f C Y) :
    Paid l m port u f C Y := by
  obtain ⟨p,hp⟩ := h.tape.uses_nonempty
  obtain ⟨q,hq,ne⟩ := h.tape.exists_other p
  have cop := h.tape.places.coprime hp hq ne.symm
  have comm : (π p u v) ≫ₐ (π q v w) = (π q u v) ≫ₐ (π p v w) := by
    rw [← wl_seq, ← wl_seq, Port.rad_comm h.tape fu.fits.valid hp hq huv huv e]
  have fv := fu.up huv
  obtain ⟨a,a'⟩ := h.rad_jet hy fu hp huv pv.rational
  obtain ⟨b,b'⟩ := h.rad_jet hy fv hp hvw pw.rational
  obtain ⟨c,c'⟩ := h.rad_jet hy fu hq huv pv.rational
  obtain ⟨d,d'⟩ := h.rad_jet hy fv hq hvw pw.rational
  refine ⟨a.src, ?_⟩
  have ej := a.coDeg_square b c d comm cop a' b' c' d'
  obtain ⟨a,a'⟩ := h.rad_denom fu hp huv C
  obtain ⟨b,b'⟩ := h.rad_denom fv hp hvw C
  obtain ⟨c,c'⟩ := h.rad_denom fu hq huv C
  obtain ⟨d,d'⟩ := h.rad_denom fv hq hvw C
  have ed := a.coDeg_square b c d comm cop a' b' c' d'
  have ev := h.slots.affine fu.toFirm fu.broad fv.broad
  have ew := h.slots.affine fu.toFirm fv.broad (fv.broad.up hvw)
  rw [e] at ev
  have due2 : due l port v f C Y - due l port u f C Y =
      due l port w f C Y - due l port v f C Y := by
    unfold due
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub, ev, ew]
  rw [← pv.eq, ← pw.eq] at due2
  unfold Bundle.rd at due2 ⊢
  unfold Bundle.coDeg at ej ed
  linarith only [due2, ej, ed]

variable [T2Space G] [SecondCountableTopology G] [JetDegreeAPI] [TiltAPI]

theorem paid_low (hy : m.Code C Y) (fw : port.Thick l w f) (lo : SlopeLower C Y k) :
    Paid l m port w f C Y := by
  obtain ⟨v,hv,h0,hk⟩ : ∃ v, w ≤ v ∧ 0 ≤ v ∧ f.mass < v+k := by
    obtain ⟨v,hv⟩ := exists_gt (max w (max 0 (f.mass-k)))
    rw [max_lt_iff, max_lt_iff, sub_lt_iff_lt_add] at hv
    exact ⟨v,hv.1.le,hv.2.1.le,hv.2.2⟩
  refine h.square (w := 2*v-w) hy.core fw.solid hv (by linarith) (by ring)
    (h.high (fw.up hv) hy lo h0 hk).1
    (h.high (fw.up (by linarith)) hy lo (by linarith) (by linarith)).1

theorem paid (fw : port.Thick l w f) (hy : m.Code C Y) : Paid l m port w f C Y := by
  obtain ⟨Z,hz,memb⟩ := h.gen.dense hy.core
  let g (y : C.Cut) :=
    rk y * (S w).coDeg (F w f) + t.mult * f.moment * C.rd Y + (T w).rd (D w f)
  have tj := h.gen.tendsto_cut fw.fits hy.core
    (.of_forall fun i => (memb i).1.core) hz
  have tg : Tendsto (fun i => (g (Z i) : EReal)) atTop (𝓝 (g Y : EReal)) :=
    (continuous_coe_real_ereal.comp
      (((continuous_rk.mul continuous_const).add continuous_const).add continuous_const)
      |>.tendsto Y).comp hz
  have le : ↑(g Y) ≤ (T w).d (J w f) := by
    by_contra! neg
    obtain ⟨c,cl,cr⟩ := exists_between neg
    obtain ⟨i,hg,hj⟩ := ((tg.eventually (lt_mem_nhds cr)).and
      (tj.eventually ((T w).degree.usc _ c cl))).exists
    obtain ⟨hc, d, k, lo⟩ := memb i
    have p := h.paid_low hc fw lo
    apply (hj.trans hg).not_ge
    rw [Bundle.degree_apply, ← p.rational.coe_rd, EReal.coe_le_coe_iff,
      sub_eq_iff_eq_add.mp p.eq]
    rw [← hy.rational.coe_rd, ← hc.rational.coe_rd, EReal.coe_le_coe_iff] at d
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left d
      (mul_nonneg h.mult.le f.moment_nonneg))) le_rfl
  have r := Bundle.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le le).ne'
  rw [← r.coe_rd, EReal.coe_le_coe_iff] at le
  exact ⟨r, le_antisymm (h.le_due fw.solid hy r) (le_sub_iff_add_le.mpr le)⟩

end Docket

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
