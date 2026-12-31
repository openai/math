module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.PointAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointForecast
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Acoustic.Response
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Shift
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Facing
import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Shadow
import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Canticle
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade

/-! # PressMark assembly -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}

open WireSys Refrain

attribute [local instance] Forecast.totalKit

variable [T2Space G] [SecondCountableTopology G]
  [Forecast] [BasedUniqueAPI] [SlotMoverAPI]

private theorem sealed (h : Weather l s)
    {H : Type} [Group H] [TopologicalSpace H] {D : R.wires.SubRightAct (TimeGroup H)}
    {π : TimeGroup G → TimeGroup H} {K : Subgroup (TimeGroup G)} {V : Set (TimeGroup G)}
    (i : W.Illustrated D) (g : Camp W D.sub l s) (p : Card (W.deck D.sub) l s K)
    (q : ∀ [Finite K], Acoustic (W.deck D.sub) l s K V (fun z => i.toSpin.act (π z))) :
    Seal W l s D π K V := by
  refine ⟨i,p,dropped h g.lamp g.lamp,?_,q.sound⟩
  dsimp only
  intro w b ok x M _
  have a := g.lamp.valid.gzero ok
  rw [← g.lamp.width a x M]
  exact mul_le_mul_of_nonneg_left (CampBudget.paid g a x M) g.lamp.mult_pos.le

variable [ResolutionAPI false] [RegularResolutionAPI] [BasedTestAPI] [BasedLiftAPI false]

private theorem frontHere (h : Weather l s) (tape : W.HasTape t) :
    Seal W l s s.D id ⊥ Set.univ := by
  have f := h.base tape
  have i : W.Illustrated s.D :=
    WireClass.illustrated h.opt.D_regular h.opt.D_scales h.opt.D_continuous
  have p := card h f.lamp (K := ⊥)
    (fun b _ => (h.theory tape).all false (by simp) b)
  apply sealed h i f p
  intro _
  refine ⟨h,f.lamp,p,Set.mem_univ _,isClosed_univ,fun _ _ _ => Iff.rfl,
    ?_,?_,fun x => i.toSpin.continuous.comp (continuous_id'.prodMk continuous_const),i.toSpin.one⟩
  · intro z _ x
    simpa using (h.turns z).sighting i.toSpin x
  · intro z k hk
    simp [show k = 1 by simpa using hk]

theorem press (h : Weather l s) (tape : W.HasTape t)
    (r : ∀ J, (fixed J s.D).sub.Regular) : Press W l s := by
  have f := h.base tape
  have g J := h.camp tape (r J) (sub_le J s.D)
  refine ⟨seeds h,?_,?_,fun J => ⟨dropped h f.lamp (g J).lamp,
    matched h (g J) (sub_le J s.D)⟩⟩
  · exact frontHere h tape
  intro J
  have i : W.Illustrated (fixed J s.D) :=
    WireClass.illustrated (r J) (scales J s.D h.opt.D_scales)
      (Refrain.continuous J s.D h.opt.D_continuous)
  have p := card h (g J).lamp (fun _ => h.fixedScope J (r J) W)
  apply sealed h i (g J) p
  intro _
  refine ⟨h,(g J).lamp,p, J.one_mem, ?_, ?_,
    fun _ hz => (h.chorusTurns J hz).sighting i.toSpin, ?_,
    fun x => i.toSpin.continuous.comp (continuous_project.prodMk continuous_const), i.toSpin.one⟩
  · have e : {z : TimeGroup G | z.2 ∈ J} =
        (fun z => (1,z.2)) ⁻¹' (K J : Set (TimeGroup G)) := by
      ext z; change _ ↔ (_,_) ∈ K J
      simp
    rw [e]
    have fin : (K J : Set (TimeGroup G)).Finite := (inferInstance : Finite (K J))
    exact fin.isClosed.preimage (continuous_const.prodMk continuous_snd)
  · intro z k hk
    exact J.mul_mem_cancel_right ((mem_K J).mp hk).2
  · intro z k hk
    have : project k = 1 := Prod.ext ((mem_K J).mp hk).1 (Subsingleton.elim _ _)
    rw [map_mul,this,mul_one]

theorem api [HaveTiltTrick] [LevelRegularFixAPI] [Jet.SetupAPI] : API where
  press full ph tape := by
    have h := Forecast.law (ph.slotSetup full) (fun _ => ph.firm)
    refine press h tape ?_
    intro J
    rw [fiber_fixed]
    exact LevelRegularFixAPI.regular_fix _ h.opt.D_regular h.opt.D_scales _
  front full ph tape := by
    have h := Forecast.law (ph.slotSetup full) (fun _ => ph.firm)
    exact ⟨seeds h,frontHere h tape⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
