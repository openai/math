module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Restricted
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.OverInclusion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.PortGlue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Mover.Valid.MoverScalar
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization

/-! # Assembly for slot transform -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open ArithmeticIntersections Arith Filter
open scoped Ac

namespace Transform

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

variable {l s}

theorem kernel_finite (k : Jet.PacketLaws l) {f : Profile G} {v : ℝ} (ok : l.SlotOK v f)
    (b : f.mass < v) :
    ↑(((t.T v).d (l.kernel v f)).toReal) = (t.T v).d (l.kernel v f) := by
  apply EReal.coe_toReal (Bundle.d_ne_top _ _)
  exact Bundle.d_ne_bot.mpr (k.rational (P₀ := .tape) (f.mass_nonneg.trans b.le) ok.regular)

theorem deg_intercept (k : Jet.PacketLaws l) (ht : t.Valid) (h : l.HasSlots)
    {w v f} (ok : l.SlotOK w f) (b : f.mass < v) :
    (l.slots.slot w f).deg = t.mult * (w * f.moment + slotIntercept l f v) := by
  have hv : 0 ≤ v := f.mass_nonneg.trans b.le
  have ok' : l.SlotOK v f := {ok with fits := Or.inl b}
  have e : QProj (l.eval v f) ((t.T v).sat (l.kernel v f)) :=
    ⟨h.valid.eval_epic ok' b, h.valid.eval_ker ok' hv⟩
  have dv := (QProj.size e (k.rational (P₀ := .tape) hv ok.regular)).2
  rw [Bundle.coDeg, (ht.neutral hv).deg] at dv
  have diff : (l.slots.slot w f).deg - (l.slots.slot v f).deg = t.mult * (w-v) * f.moment := by
    rcases le_total v w with le|le
    · exact h.valid.deg ok' le
    rw [← neg_sub, h.valid.deg ok le, Tape.Label.slots_mult]
    ring
  rw [dv, sub_eq_iff_eq_add] at diff
  rw [diff, slotIntercept]
  have := ht.mult_pos.ne'
  field_simp
  ring

variable [Ambient R] [T2Space G] [SecondCountableTopology G]
  [Jet.PacketAPI] [SlotMoverAPI] [Resolutions] [BasedLifts] [BasedTestAPI] [OptimizationAPI]

theorem facts (h : SlotSetup l s) (c : Bool) (hc : c = true → R.FormComplete) :
    Facts l s c := by
  let S := here s c
  let T := here s false
  have k := h.toSetup.packetLaws
  have jets := h.slotJets
  have hs : S.Horizontal s c := jets.horiz c hc
  have vt : T.Horizontal s false := jets.horiz false (by simp)
  have all : S.AllSlots l := jets.all c hc
  have ml := h.moverLaws hs hs.toValid le_rfl
  have sl := ml.slots
  have val := sl.valid.toValid
  have broad {w f} (ok : l.SlotOK w f) : (S.slots l).GOK w 0 f :=
    val.gzero (all.ok ok)
  have vs := s.D.sub.horiz_valid c hc
  have vt' := s.D.sub.horiz_valid false (by simp)
  refine ⟨hs,jets.ambient,ml,all,fun ok => val.rank (all.ok ok),
    fun ok => kernel_finite k ok, ?_, ?_, ?_, ?_, jets.right,
    jets.translate c hc, ?_, ?_, ?_⟩
  · intro w f v ok b
    rw [← deg_intercept k h.tape jets.ambient ok b]
    exact (S.realize.deg_eq _).symm.trans (R.deg_iso (sl.valid.compare_iso (all.ok ok)).iso)
  · intro w f ok X
    have eq := (ml.hasJet (broad ok)).valid.rank (S.H.η X)
    rw [Profile.mass_zero, sub_zero] at eq
    exact (S.H.rank_iso ((phi l s c w f).fiber.app X)).trans eq

  · intro w f ok X
    have eq := (ml.hasJet (broad ok)).valid.affine X
    have deg : ((S.slots l).grade w 0 f).deg = (slot l s c w f).deg :=
      S.H.deg_iso (val.inc_zero_isIso w f).iso
    rw [Profile.moment_zero, sub_zero, deg, add_comm, mul_comm _ (S.H.rk X)] at eq
    exact eq
  · intro w f ok
    exact (ml.mover (broad ok)).valid.toValid.scalar
  · intro w f ok z
    have scaled := WireClass.all.translate_scaled vs h.good.optimizerLaws.D_scales z
    obtain ⟨a,_,ha⟩ := scaled.2
    have mv : ∀ g, S.Moves S l (s.D.translate c z) g (g.right z) := jets.translate c hc z
    have z0 := mv 0
    rw [Profile.right_zero] at z0
    exact jets.post hs hs.toValid hs.toValid le_rfl le_rfl
      (rank_of_lifts vs.full hs.generates scaled.1) ⟨_,ha⟩
      (broad ok) (broad (jets.right ok z)) z0 (mv f)
  · exact WireSys.Sub.exists_inclusion le_rfl (by simp) vt' vs
  · intro i w f hi ok
    have le : false ≤ c := by simp
    have oi := over_inclusion hi vt' vs
    have alt := jets.all false (by simp)
    have st := jets.lift vt.cutExact
    have bt := st.valid.toValid.gzero (alt.ok ok)
    obtain ⟨post,_⟩ := jets.post vt vt.toValid hs.toValid le_rfl le
      i.rank_eq (show ∃ r, i.Affine r 0 from
        ⟨1, fun X => by simpa using i.deg_eq X⟩)
      bt (broad ok) (jets.over st sl oi 0) (jets.over st sl oi f)

    obtain ⟨pre,_⟩ := jets.pre vt hs hs.toValid le le_rfl (m := i) oi (broad ok)
    exact ⟨post.trans pre⟩

end Transform

public theorem transformAPI [Jet.PacketAPI] [SlotMoverAPI] [Jet.SetupAPI] [Resolutions]
    [BasedLifts] [BasedTestAPI] [OptimizationAPI] : TransformAPI where
  facts := Transform.facts

end OAI.NumberTheory.Langlands.FundamentalCurve
