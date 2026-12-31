module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Censor
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Beat.Bark

/-!
# The short-time brake
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open _root_.MeasureTheory TimeGroup Set
open scoped ENNReal

namespace Beat

variable (b : Beat) {G : Type} [TopologicalSpace G] [Group G]

/-- Off quotient kernel, in a short band. -/
def band (q : LieQuotient G) :=
  rect (-b.t) b.t (q.proj ⁻¹' {1}ᶜ)

variable [MeasurableSpace G] [BorelSpace G]
lemma band_meas (q : LieQuotient G) : MeasurableSet (b.band q) :=
  .prod (measurableSet_Ioc.preimage continuous_toAdd.measurable)
    ((measurableSet_singleton _).compl.preimage q.proj.continuous.measurable)

variable [CompactSpace G]

/-- A cap profile. -/
def brake (q : LieQuotient G) : Profile G :=
  Profile.strip (b.band_meas q) isCompact_closure_rect 4

set_option backward.isDefEq.respectTransparency.types false in
lemma fee (q : LieQuotient G) (μ) : (b.brake q).fee μ = 4 * μ (b.band q) := by
  simp [brake,Profile.fee_strip]


lemma caps {q : LieQuotient G} {e} (h : Through q e) :
    Contact.Caps (b.bark e) (b.bark eᶜ) (b.brake q) := by
  intro a z ha hz
  obtain ⟨⟨x,y⟩,i,v⟩ := b.one h.measurableSet ha.ne'
  obtain ⟨⟨x',y'⟩,j,w⟩ := b.one h.compl.measurableSet hz.ne'
  replace j : a.2 * z.2 ∉ e := j
  have u : z ∈ b.band q := by
    constructor
    · change z.1.toAdd ∈ Ioc (-b.t) b.t
      simp only [Prod.fst_mul,toAdd_mul] at x' y'
      constructor <;> linarith
    · intro (k : q.proj z.2 = 1)
      obtain ⟨_,_,rfl⟩ := h
      simp only [mem_preimage,map_mul,k,mul_one] at j
      exact j i
  have s : scale a < 2 :=
    (Real.exp_lt_exp.mpr (y.trans_lt b.small)).trans_eq (Real.exp_log (by norm_num))
  erw [v,w,brake,Profile.coe_strip, indicator_of_mem u]
  norm_num
  linarith

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
lemma band_conj (q : LieQuotient G) (z : TimeGroup G) :
    (fun y => z * y * z⁻¹) ⁻¹' b.band q = b.band q := by
  ext y
  simp [band,rect]
lemma zero_time (p : Nat.Primes) {s} (h : s ∈ (Place.ratEquiv.symm (some p)).times)
    (i : s ∈ Ioc (-b.t) b.t) : s = 0 := by
  have j : b.t < (Place.ratEquiv.symm (some p)).period := by
    rw [Place.ratEquiv_symm_some]
    have h : 2 ≤ (FinPlace.ratEquiv.symm p).q := (FinPlace.ratEquiv.symm p).one_lt_q
    exact b.small.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h))
  rcases lt_trichotomy 0 s with a|a|a
  · exact (not_lt_of_ge ((Place.isGLB_period _).1 ⟨h,a⟩) (i.2.trans_lt j)).elim
  · exact a.symm
  · exact (not_lt_of_ge ((Place.isGLB_period _).1 ⟨AddSubgroup.neg_mem _ h,neg_pos.mpr a⟩)
      ((neg_lt.mp i.1).trans j)).elim

open Tower
variable {B : Base} [B.R.NeutralTensor]
  {T : Tower B} [SecondCountableTopology T.K]
  [∀ L : T.Level, L.CompactLaws] [T.high.ContactLaws]
  {q : LieQuotient T.K}

lemma fee_eq {x y : T.high.CompactPt} (h : x.label = y.label) :
    (b.brake q).fee (T.high.contact x) = (b.brake q).fee (T.high.contact y) := by
  obtain ⟨z,rfl⟩ := (Level.CompactLaws.label_eq ..).mp h
  rw [fee,fee, Level.ContactLaws.contact_smul,Measure.map_apply (by fun_prop) (b.band_meas q),band_conj]

variable [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

lemma fee_zero {S} (a : Clear T.canvas S q) {x : T.high.CompactPt}
    {p} (h : p ∈ S.val) (hx : x.label = p) :
    (b.brake q).fee (T.high.contact x) = 0 := by
  suffices T.high.contact x (b.band q) = 0 by simp [fee,this]
  rw [← compl_mem_ae_iff]
  filter_upwards [(Level.ContactLaws.good_contact x).ae_mem]
  rintro ⟨s,k⟩ (f : _ • x = x) ⟨i,j⟩
  have : s.toAdd ∈ (Place.ratEquiv.symm x.label).times :=
    (Level.CompactLaws.times ..).mpr ⟨_,f,rfl⟩
  rw [hx] at this
  obtain rfl : s = 1 := b.zero_time p this i
  have : k ∈ q.kernel :=
    a (T.high.circles.generate _ ⟨p,h,_,⟨x,hx,rfl⟩,
      congrArg Level.CompactPt.pt f⟩)
  exact j ((LieQuotient.proj_eq_one ..).mpr this)

lemma hibernation
    (fin : ∀ p : Nat.Primes, ∀ x : T.high.CompactPt, x.label = p →
        T.high.contact x (b.band q) < ∞) :
    ∃ d, (∀ p, 0 ≤ d p) ∧ Safe T q d ∧
      ∀ p : Nat.Primes, ∀ x : T.high.CompactPt, x.label = p →
        (b.brake q).fee (T.high.contact x) ≤ ENNReal.ofReal (d p) := by
  let x := fun p : Nat.Primes => T.high.compactPt p (Classical.arbitrary _)
  have l (p) : (x p).label = p := Level.CompactLaws.label_compactPt ..
  refine ⟨fun p => ((b.brake q).fee (T.high.contact (x p))).toReal,
    fun _ => ENNReal.toReal_nonneg, fun _ c p m => ?_,fun p y h => ?_⟩
  · beta_reduce
    rw [fee_zero _ c m (l p), ENNReal.toReal_zero]
  · beta_reduce
    rw [fee_eq b (h.trans (l p).symm)]
    rw [fee, ENNReal.ofReal_toReal (ENNReal.mul_lt_top (by norm_num) (fin p _ (l p))).ne]

end Beat
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
