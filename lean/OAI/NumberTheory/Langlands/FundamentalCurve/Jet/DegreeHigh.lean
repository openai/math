module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeUpper
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JetDegreeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Exact degree from section generation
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

open _root_.MeasureTheory
open scoped ENNReal

section

variable [Ambient R] {C : R.Bundle} {Y : C.Cut} {k : ℝ}


private theorem sub_total (hr : C.Rational Y) : hr.subbundle.degree.total = C.rd Y := by
  change (hr.subbundle.d ⊤).toReal = _
  rw [Bundle.d_top, Bundle.rd, hr.d_eq_subbundle]

theorem SlopeLower.ae (lo : SlopeLower C Y k) (hr : C.Rational Y) :
    ∀ᵐ x ∂hr.subbundle.slope, k ≤ x := by
  apply Score.ae_ge_iff.mpr
  apply (hr.subbundle.degree.constant_le_hn_iff _).mpr
  intro x
  rw [sub_total, EReal.coe_sub, hr.coe_rd, EReal.le_sub_iff_add_le
    (.inl (EReal.coe_ne_bot _)) (by simp),
    Sb.rk_top]
  have p := lo (Y.incl.push x) (by simpa using Y.incl.push_le_range x)
  rw [hr.d_incl_push, show rk (Y.incl.push x) = rk x from
    (len R.G).sb_push_monic Y.incl_monic x] at p
  exact p

private theorem lin_slope (hr : C.Rational Y) (f : ℝ → ℝ≥0∞) (a b : ℝ)
    (hf : ∀ᵐ x ∂hr.subbundle.slope, (f x : EReal) = ((a + b * x : ℝ) : EReal)) :
    (↑(∫⁻ x, f x ∂hr.subbundle.slope) : EReal) = ((rk Y * a + b * C.rd Y : ℝ) : EReal) := by
  let μ := hr.subbundle.slope
  have hn : 0 ≤ᵐ[μ] fun x => a + b * x := hf.mono fun x e => EReal.coe_nonneg.mp
    (e ▸ EReal.coe_ennreal_nonneg _)
  have he : f =ᵐ[μ] fun x => ENNReal.ofReal (a + b * x) := hf.mono fun x e => by
    change f x = ENNReal.ofReal _
    rw [← EReal.toENNReal_coe (x := f x), e]
    rfl
  have hi : Integrable (fun x => b*x) μ :=
    Integrable.const_mul hr.subbundle.degree.hn_l1 _
  have hm : (∫ x, x ∂μ) = C.rd Y :=
    hr.subbundle.degree.mean_hn.trans (sub_total hr)
  have hv : μ.real Set.univ = rk Y :=
    hr.subbundle.hn.law_real_univ.trans (Sb.rk_top _)
  rw [lintegral_congr_ae he, ← ofReal_integral_eq_lintegral_ofReal
    (f := fun x => a+b*x) ((integrable_const a).add hi) hn, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg_of_ae hn), integral_add (integrable_const _) hi,
    integral_const, smul_eq_mul, integral_const_mul, hm, hv]

end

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

local notation "K" => jetSource l

private theorem height_value (hf : port.Thick l w f) (x : ℝ) (hx : f.mass < w+x) :
    (↑(ENNReal.ofReal (K).mult * (K).height (w+x) f) : EReal) =
      (((S w).coDeg (F w f) + t.mult * f.moment * x : ℝ) : EReal) := by
  have hpos := f.mass_nonneg.trans hx.le
  let tt' := Port.tape (L := L)
  have hb : tt'.Broad (w+x) f := hx
  have u : port.Broad (w+x) f := by
    cases port
    · exact hb
    · exact hf.broad
  have e := h.slots.affine hf.toFirm hf.broad u
  rw [← h.slots.res_degree hf.toFirm hb port.le_tape u, add_sub_cancel_left,
    sub_eq_iff_eq_add'] at e
  have hn : (tt'.S t (w+x)).Neutral := h.good.source.neutral hpos
  rw [h.good.mult_height hpos, ← e, Bundle.coDeg, hn.deg, zero_sub, EReal.coe_neg]
  change (↑((tt'.S t (w+x)).height (tt'.F l (w+x) f)) : EReal) = _
  rw [hn.coe_height]
  exact congrArg Neg.neg (h.slots.rational hb.fits.valid hf.regular).coe_rd.symm

variable [T2Space G] [SecondCountableTopology G] [JetDegreeAPI]
variable (hf : port.Thick l w f) (hy : m.Code C Y) (lo : SlopeLower C Y k)
variable (hw : 0 ≤ w) (hm : f.mass < w+k)

include hf hy lo hw hm

local notation "A" => C.tensor (t.T w)
local notation "π" => C.obj ◁ₐ port.ev t w

/-- Cost of sections vanishing up to the packet. -/
theorem cost_prior :
    (A).d ((K).prior m w C Y f) = ((-due l port w f C Y : ℝ) : EReal) := by
  obtain ⟨g,dg,hg⟩ := hf.lsc
  rw [Profile.dist_eq_zero_iff] at dg
  have e : (K).prior m w C Y f = (K).prior m w C Y g := by
    unfold KernelSource.prior
    rw [h.good.ker_congr_ae hw dg]
  have n : (C.tensor ((K).T w)).Neutral :=
    hy.core.neutral.tensor (h.good.source.neutral hw)
  change (C.tensor ((K).T w)).d _ = _
  rw [e, ← n.neg_height, h.good.height_prior hy hw hg,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, EReal.coe_neg]
  congr 1
  apply lin_slope
  filter_upwards [lo.ae hy.rational] with x hx
  rw [← h.good.height_congr_ae _ dg]
  exact h.height_value hf x (hm.trans_le (by gcongr))

variable [TiltAPI]

theorem high :
    Paid l m port w f C Y ∧
    (π).push ((A).sat (Γ w)) ⊔ (T w).sat (D w f) = (T w).sat (J w f) := by
  have map : (A).map (T w) (π) = C.gen ◁ₐ port.evG t w := by
    rw [Bundle.map_tensor, Bundle.map_aid]
  have ep : Γ w ⊓ ((A).map (T w) (π)).pull (D w f) = (K).prior m w C Y f := by
    rw [map, Port.evD h.tape h.label hw hf.fits]; rfl
  have ej : ((A).map (T w) (π)).push (Γ w) ⊔ D w f = J w f := by
    rw [map]
    exact (h.gen.lift hf.fits).image_eq hy lo hw hm.le
  have d0 : (A).d (Γ w) = 0 := h.sec.clear_sections hw hy.core
  have c0 : (A).rd (Γ w) = 0 := by rw [Bundle.rd, d0, EReal.toReal_zero]
  have cp : (A).rd ((K).prior m w C Y f) = -due l port w f C Y := by
    rw [Bundle.rd, h.cost_prior hf hy lo hw hm, EReal.toReal_coe]
  have hs : (A).Rational (Γ w) := Bundle.d_ne_bot.mp (by rw [d0]; simp)
  have hd := h.den hf.solid C
  have hr : (T w).Rational (J w f) := ej ▸ (hs.push (T w) (π)).sup hd
  have ex := hs.rd_exchange hd (π)
  rw [ej, ep, cp, c0] at ex
  have up := h.le_due hf.solid hy hr
  refine ⟨⟨hr, le_antisymm up (by linarith only [ex])⟩, ?_⟩
  rw [← ej]
  apply hs.sat_exchange hd
  rw [ej, ep, cp, c0]
  linarith only [up]

end Docket

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
