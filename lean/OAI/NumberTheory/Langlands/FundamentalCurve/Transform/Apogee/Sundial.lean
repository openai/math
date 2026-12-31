module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Swivel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
public import OAI.NumberTheory.Langlands.FundamentalCurve.DescendGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsTheory
import OAI.NumberTheory.Langlands.ColumnLift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.SeedDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.GradeColumn

/-! # Reed in the realizable case -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {s : Sample P G} {l : t.Label G} {w : ℝ} {f : Profile G}

variable (l s f) (c : Bool)

def dial : Reed (stage s c) t where
  val v := slot l s c v f
  rad p u v := ((here s c).slots l).rad p u v f
  ev v n := (here s c).eval l v f n

variable {l s f c}


variable (h : Transform.Facts l s c) (ok : l.SlotOK w f)
    (v : (s.D.sub.horiz c).Valid c)
local notation "S" => here s c


include h ok v in
theorem temper (k : Jet.PacketLaws l) : (dial s l f c).Temper l w f where
  col := (h.mover.slots.valid.toValid.regular f).mono (fun _ ha =>
    h.mover.slots.valid.mono (h.all.ok ok) ha)
  epi a b := h.mover.slots.eval_epic h.ambient (h.mover.slots.valid.mono (h.all.ok ok) a) b

  eval_rad hp a b z := h.mover.slots.eval_rad h.ambient
    (h.mover.slots.valid.mono (h.all.ok ok) a) hp (f.mass_nonneg.trans z.le) b
  kernel := by
    let := basedFibers
    intro u a b n
    obtain ⟨q,e⟩ := v.full ((S).evalFiber l u f n)
    refine ⟨q, (v.realize_cut _).symm.trans ?_, ?_⟩
    · rw [e]
      exact h.mover.slots.realize_evalFiber h.ambient k (h.mover.slots.valid.mono (h.all.ok ok) a)
        (f.mass_nonneg.trans b.le) n
    · refine Eq.trans ?_ e.symm
      exact (((S).F.bundle n.inN).fiber_ker (((S).slots l).slot u f) _).symm

include h ok

local notation "θ" => h.all.ok ok

@[implicit_reducible]
def hand : Flash (stage s c) ((dial s l f c).val w) :=
  swivel (h.mover.hasJet (h.mover.slots.valid.gzero θ)).based
    (h.mover.slots.valid.inc_zero_isIso w f).iso

local notation "r" => dial s l f c
local notation "sp" => h.mover.slots.slotPlate θ

variable {X : R.N}

include v in
private theorem hand_real (y : s.D.sub.sys.pred X) :
    (((S).realize.frame X).tensor sp).cut ((hand h ok).cut ((stage s c).cut y)) =
      l.seedJet s w f (R.ofN X) (s.D.sub.incl y) := by
  have a := h.mover.slots.valid.gzero θ
  have i : (h.mover.slots.plate a).Arrow sp (((S).slots l).inc w 0 f) (l.slots.inc w 0 f) :=
    (h.mover.slots.covers_inc a).eq
  have e : ((((S).realize.frame X).tensor (h.mover.slots.plate a))).cut
      ((h.mover.hasJet a).based.cut ((stage s c).cut y)) =
        l.gradeJet s w 0 f (R.ofN X) (s.D.sub.incl y) := by
    rw [h.mover.slots.plate_cut, (h.mover.hasJet a).based_cut, (h.mover.hasJet a).realize_cut]
    erw [v.realize_cut]
    rfl
  erw [hand, swivel_cut]
  erw [(((S).realize.frame X).id.tensor i).push, e, fiberLeft]
  unfold Tape.Label.gradeJet

  let u : @IsoA R.B (l.slots.grade w 0 f : R.B) (l.slots.slot w f) :=
    isoObj (h.ambient.valid.inc_zero_isIso w f).iso
  exact ((tLeft (R.ofN X).gen).map_isIso
    (R.gen.map_isIso u.hom_isIso)).epic.push_pull _

private theorem raise_real (τ : Raise t X) (a : w ≤ τ.v) (b : f.mass < τ.v) :
    (((S).realize.frame X).tensor sp).cut (τ.out r w) =
    ((R.ofN X).gen ◁ₐ (l.slots.slot w f).map _ (l.slots.rad τ.p w τ.v f)).pull
      (((R.ofN X).gen ◁ₐ (t.T τ.v).map _ (l.eval τ.v f)).push
        (((R.ofN τ.Z).map ((R.ofN X).tensor (R.ofN τ.n.inN)) τ.step).range)) := by
  have d := h.mover.slots.valid.mono θ a
  refine (extractGrade_cut (S).realize.toBasedTMap (N := τ.n.inN) τ.step
    (x := sp) (y := h.mover.slots.slotPlate d)
    (h.mover.slots.covers_eval d (f.mass_nonneg.trans b.le) τ.n).eq
    (h.mover.slots.covers_rad θ τ.used a).eq).trans ?_
  unfold extractGrade
  congr 5
  exact Mor.seq_aid (R.obj.map (WireClass.all.incl.map τ.step))


open Jet
variable (e : SlotEstimates l s)
variable (mem : ∀ {X : R.N} (p : R.wires.pred X), s.D.sub.mem p ↔ s.Core (R.ofN X) p)
include e mem

omit h in
private theorem eval_le (y : s.D.sub.sys.pred X) (b : f.mass < w) :
    ((R.ofN X).gen ◁ₐ (t.T w).map _ (l.eval w f)).push
        ((jetSource l).sections s w (R.ofN X) (s.D.sub.incl y)) ≤
      l.seedJet s w f (R.ofN X) (s.D.sub.incl y) := by
  have hp : (Port.tape (L := L)).Broad w f := b
  have hy : s.Core (R.ofN X) (s.D.sub.incl y) := (mem _).mp y.property
  erw [Mor.push_le_iff, e.port_pull ok hp hy]
  refine le_trans ?_ ((e.lift hp.fits).image_le hy (f.mass_nonneg.trans b.le))
  have a : (R.ofN X).gen ◁ₐ Port.tape.evG t w = aid ((R.ofN X).gen ⊗ₒ (t.T w).gen) := by
    change _ ◁ₐ (t.T w).map (t.T w) (aid _) = _
    rw [Bundle.map_aid]
    simp
  unfold baseImage
  erw [a, Mor.aid_push]
  exact le_sup_left

include v

private theorem hand_lower (y : s.D.sub.sys.pred X) (τ : Raise t X) (a : w ≤ τ.v)
    (b : f.mass < τ.v) (on : τ.On l s y) :
    τ.out r w ≤ (hand h ok).cut ((stage s c).cut y) := by
  apply ((((S).realize.frame X).tensor sp).le_iff (S).realize.rank_eq).mp
  have hy : s.Core (R.ofN X) (s.D.sub.incl y) := (mem _).mp y.property
  rw [hand_real h ok v, raise_real h ok _ a b, ← e.seed_rad ok hy τ.used a]
  exact Mor.pull_mono _ ((Mor.push_mono _ on).trans
    (eval_le (h.ambient.valid.mono ok a) e mem y b))


variable (sec : (jetSource l).SectionLaws s)
open Filter Topology

omit mem in
include sec in
private theorem hand_attain (y : s.D.sub.sys.pred X)
    (hy : s.Code (R.ofN X) (s.D.sub.incl y)) {k} (hk : SlopeLower (R.ofN X) (s.D.sub.incl y) k)
    (a : ℝ) :
    ∃ τ : Raise t X, a < τ.v ∧ τ.On l s y ∧ τ.out r w = (hand h ok).cut ((stage s c).cut y) := by
  obtain ⟨u,hu,au,bu,ku⟩ : ∃ u, w ≤ u ∧ a < u ∧ f.mass < u ∧ f.mass ≤ u + k :=
    ⟨|w| + |a| + |f.mass| + |k| + 1, by grind, by grind, by grind, by grind⟩
  have nn := f.mass_nonneg.trans bu.le
  have n := e.setup.hasTape nn
  obtain ⟨Z,g,hg⟩ := WireClass.arrow_clear (W := .all) (X ⊗ₒ n.inN) (sec.clear_sections nn hy.core)
  obtain ⟨p,hp⟩ := e.valid.infinite.nonempty
  let τ : Raise t X := ⟨p,u,hp,n,Z,g⟩
  refine ⟨τ,au,hg.le,?_⟩
  apply ((((S).realize.frame X).tensor sp).isometry (S).realize.rank_eq).injective
  rw [hand_real h ok v, raise_real h ok τ hu bu]
  erw [hg, e.seed_eval hy hk (e.valid.mono ok hu) nn bu ku,
    e.seed_rad ok hy.core hp hu]


include sec

theorem actual :
    Lamp l s (stage s c) w f (phi l s c w f) := by
  refine ⟨r, hand h ok,
    ⟨temper h ok v e.packet, ?_, ?_, fun y => hand_lower h ok v e mem y, ?_⟩, rfl⟩
  · intro Y
    have inj := h.mover.hasJet (h.mover.slots.valid.gzero θ)
    have d := inj.valid.rank Y
    rw [Profile.mass_zero, sub_zero] at d
    exact d
  · intro Y
    refine (h.degree ok Y).trans ?_
    have dg := R.deg_iso (sp).i
    rw [(S).realize.deg_eq] at dg
    rw [← show (slot l s c w f).deg = (l.slots.slot w f).deg from dg]
    ring!
  · intro X a y
    have hy : s.Core (R.ofN X) (s.D.sub.incl y) := (mem _).mp y.property
    obtain ⟨p,t,A⟩ := e.dense hy
    let q (n : ℕ) : s.D.sub.sys.pred X := ⟨p n,(mem _).mpr (A n).1.core⟩
    have t' : Tendsto q atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero] at t ⊢
      exact t
    exact mem_closure_of_tendsto t' (Eventually.of_forall fun n =>
      hand_attain h ok v e sec (q n) (A n).1 (A n).2.2.choose_spec a)

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
