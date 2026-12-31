module

public import OAI.NumberTheory.Langlands.Base.Rigidity.BraidRigidity
public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
public import OAI.NumberTheory.Langlands.TowerSpectrum
public import OAI.NumberTheory.Langlands.OrbitsScene
public import OAI.NumberTheory.Langlands.PointEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.SceneCross
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.SceneTime
import OAI.NumberTheory.Langlands.ArtinMean
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
import OAI.NumberTheory.Langlands.LFieldConjugations
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw

/-! Reduce rigidity to uniqueness for the scalar archimedean lit sheet. -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve Profile GField TimeGroup _root_.MeasureTheory

namespace ArithmeticIntersections.PrimeMotion

variable {B : Base} [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

    (m : PrimeMotion B.P G)

@[expose] def Staged : Prop :=
  ∃ (L : ℝ) (t : Tape B.P L) (l : t.Label G), OrbitScene l m

/-- Support is nontrivial. -/
@[expose] def Lit {v : B.R.Place} (e : v.Eval) : Prop :=
  ∃ z ∈ m.depthSupport e, z ≠ 1

/-- Scalar (or Qi) archimedean uniqueness: among ambient evaluations
with nontrivial contact, tangent is unique. -/
@[expose] def ArchUnique : Prop :=
  ∀ ⦃e d : B.infinity.Eval⦄, m.Lit e → m.Lit d →
    m.D.restrictSpec e.point = m.D.restrictSpec d.point

variable {m}

omit [B.R.NeutralTensor] in
theorem ContactLaw.lit (h : m.ContactLaw) {v : B.R.Place} {e : v.Eval} {a : Profile G}
    (ha : a.ContactTest) (hp : 0 < m.contactDepth e a) : m.Lit e := by
  obtain ⟨z,hz,hb⟩ := h.exists_mem_support e ha hp
  exact ⟨_,hz,fun he => ha.off (he ▸ hb)⟩

variable (h : m.Staged)
include h

theorem Staged.level : m.IsLevel := by
  obtain ⟨_,_,_,s⟩ := h
  exact s.level

theorem Staged.contact : m.ContactLaw := by
  obtain ⟨_,_,_,s⟩ := h
  exact s.contact

variable [SlopeKit B.R] [EvalPointKit B.R] {v : B.R.Place} {e : v.Eval}

theorem Staged.ng (hl : m.Lit e) :
    ¬(m.D.restrictSpec e.point).IsGeneric := by
  obtain ⟨_,_,_,s⟩ := h
  obtain ⟨_,hz,hne⟩ := hl
  exact s.ng_of_mem hz hne

theorem Staged.mul {z w} (hz : z ∈ m.depthSupport e) (hw : w ∈ m.depthSupport e) :
    z * w ∈ m.depthSupport e := by
  by_cases hn : z = 1
  · simpa [hn]
  let x : m.Pt := ⟨_, h.ng ⟨z,hz,hn⟩⟩
  obtain ⟨_,_,_,s⟩ := h
  rw [s.depthSupport_iff (x := x) rfl] at hz hw ⊢
  rw [mul_smul, hw, hz]

end ArithmeticIntersections.PrimeMotion

namespace Base.Prelim

variable {B : Base} [B.R.NeutralTensor] [SlopeKit B.R] [EvalPointKit B.R]
    [HavePointCore] (p : B.Prelim)

include p

/-- Applies in particular at scalar and Qi. -/
theorem time {F : GField} {c : F.G} (hc : archMean F = archLambda c)
    (h : (B.artin F).Staged) {e : B.infinity.Eval} (hl : (B.artin F).Lit e) (a) :
    (a,1) ∈ (B.artin F).depthSupport e := by
  obtain ⟨_,_,_,s⟩ := h
  obtain ⟨z,hz,hne⟩ := hl
  refine s.depthSupport_time (v := B.infinity) (p.finite F none)
    (finiteOffOne_archLambda c) (fun b hb => ?_) hz hne a
  rw [p.arch_depth F (s.contact.cone hb), hc]

private theorem full_qi (h : (B.artin qi).Staged) :
    ∃ e : B.infinity.Eval, (B.artin qi).Lit e ∧
      ∀ z, z ∈ (B.artin qi).depthSupport e := by
  let y : TimeGroup qi.G := (1,qiConj)
  have hy : y ≠ 1 := fun he => qiConj_ne_one (congrArg Prod.snd he)
  have hc := archMean_singleton qi conjugations_qi
  obtain ⟨b,hb,hsub,hp⟩ := ContactTest.exists_pos
    ((isOpen_discrete ({qiConj} : Set qi.G)).preimage continuous_snd) (z := y) rfl hy
  have hm : 0 < ∫⁻ e, (B.artin qi).contactDepth e b ∂B.infinity.law := by
    rw [p.arch_depth qi (h.contact.cone hb), hc]
    refine pos_iff_ne_zero.mpr ?_
    rw [Ne, lintegral_eq_zero_iff' (hb.continuous.measurable.ennreal_ofReal.aemeasurable)]
    intro hn
    have ho : IsOpen {z | 0 < b z} := isOpen_lt continuous_const hb.continuous
    apply (archLambda_pos qiConj ho (z := y) hp (.inr rfl)).ne'
    refine measure_mono_null ?_ (ae_iff.mp hn)
    intro z hz hn
    exact not_lt.mpr (ENNReal.ofReal_eq_zero.mp hn) hz
  obtain ⟨e,hpos⟩ : ∃ e : B.infinity.Eval, 0 < (B.artin qi).contactDepth e b := by
    by_contra! hn
    exact hm.not_ge ((lintegral_mono (g := fun _ => 0) hn).trans (by simp))
  have hl := h.contact.lit hb hpos
  obtain ⟨z,hz,hzs⟩ := h.contact.exists_mem_support e hb hpos
  have hz' : z.2 = qiConj := hsub hzs
  refine ⟨e, hl, ?_⟩
  rintro ⟨a,g⟩
  rcases qi_cases g with rfl|rfl
  · exact p.time hc h hl a
  · rw [show (a, qiConj) = (a / z.1,1) * z by ext <;> simp [hz']]
    exact h.mul (p.time hc h hl _) hz

open ScalarArtin

theorem lit_scalar {K : GField} {c : K.G} (hc : archMean K = archLambda c)
    (h : (B.artin K).Staged) (k : (B.artin F).Staged) {e : B.infinity.Eval}
    (hl : (B.artin K).Lit e) : (B.artin F).Lit e := by
  obtain ⟨a,ha⟩ := exists_ne (1 : Multiplicative ℝ)
  refine ⟨map proj (a, (1 : K.G)), ?_, fun he => ha (congrArg Prod.fst he)⟩
  rw [← h.contact.image_depthSupport e k.contact k.level surjective_proj (transition _)]
  exact ⟨_, p.time hc h hl a, rfl⟩

end Base.Prelim

namespace Base.Prelim

open ScalarArtin

variable {B : Base} [B.Valid] [B.R.NeutralTensor] [EvalPointKit B.R]
    [HaveLieSpectrum] (p : B.Prelim)

include p

private theorem unique_qi [SlopeKit B.R] (h : (B.artin qi).Staged)
    (k : (B.artin F).Staged) (u : (B.artin F).ArchUnique) :
    (B.artin qi).ArchUnique := by
  obtain ⟨e,he,hW⟩ := p.full_qi h
  let x : (B.artin qi).Pt := ⟨_, h.ng he⟩
  have q := HaveLieSpectrum.quotient h.level k.level (transition _)
  have hc := archMean_singleton qi conjugations_qi
  have eq (d : B.infinity.Eval) (hd : (B.artin qi).Lit d) :
    (B.artin qi).D.restrictSpec d.point = x.toPoint := by
    obtain ⟨z, -, hz⟩ := q.fiber
      ((HaveRestricts.realize q.le e.point).trans ((u
        (p.lit_scalar hc h k he) (p.lit_scalar hc h k hd)).trans
        (HaveRestricts.realize q.le d.point).symm))
    obtain ⟨_, _, _, s⟩ := h
    exact hz.symm.trans (congrArg WireSys.SubRightAct.Pt.toPoint
      (s.smul_of_mem (x := x) rfl (hW z)))
  exact fun _ _ ha hb => (eq _ ha).trans (eq _ hb).symm

theorem rigid [SlopeTensor B.R] (h : ∀ K, (B.artin K).Staged)
    (u : (B.artin F).ArchUnique) : B.Rigidity where
  noCross ha hb e d he := by
    by_contra! hd
    have hu := p.unique_qi (h _) (h _) u
    obtain ⟨_,_,_,s⟩ := h qi
    have hx := hu (s.contact.lit hb (zero_le.trans_lt he))
      (s.contact.lit ha (zero_le.trans_lt hd))
    exact hd.not_ge (s.no_cross (p.finite qi none) ha hb hx he)
  mul K _ := (h K).mul

end Base.Prelim
end OAI.NumberTheory.Langlands
