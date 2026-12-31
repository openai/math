module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Move
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
public import OAI.NumberTheory.Langlands.SlotsSetup
import OAI.NumberTheory.Langlands.LiftBroad
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.RealizeGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.GradeColumn
import OAI.NumberTheory.Langlands.ColumnLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedCovers
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Construction of moves and compatibility on grades -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.HStage

open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} [R.NeutralTensor] {W : WireClass R} {S T : HStage R W}
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G}

variable (S T l) in
structure MoveContext : Prop where
  src : S.HasSlots l
  tgt : T.HasSlots l
  amb : l.HasSlots
  tape : W.HasTape t

variable {m : BasedTMap S.F T.F} {f g : Profile G} {u w : ℝ}

theorem KernelMove.moves (h : S.KernelMove T l m f g) (c : S.MoveContext T l) :
    S.Moves T l m f g := by
  let A := S.slots l
  let B := T.slots l
  let s : Set ℝ := {w | A.OK w f ∧ B.OK w g}
  let t' : Set ℝ := {w | w ∈ s ∧ f.mass < w ∧ g.mass < w}
  have a : A.Valid := c.src.valid.toValid
  have b : B.Valid := c.tgt.valid.toValid
  have up : ∀ ⦃x y⦄, x ∈ s → x ≤ y → y ∈ s :=
    fun _ _ h l => ⟨a.mono h.1 l,b.mono h.2 l⟩
  have up' : ∀ ⦃x y⦄, x ∈ t' → x ≤ y → y ∈ t' :=
    fun _ _ h l => ⟨up h.1 l,h.2.1.trans_le l,h.2.2.trans_le l⟩
  have cof : ∀ u ∈ s, ∃ w ∈ t', u ≤ w := by
    intro u hu
    obtain ⟨w,hw⟩ := exists_gt (max (max f.mass g.mass) u)
    rw [max_lt_iff,max_lt_iff] at hw
    exact ⟨w,⟨up hu hw.2.le,hw.1⟩,hw.2.le⟩
  have nn {w} (hw : w ∈ t') := f.mass_nonneg.trans hw.2.1.le
  choose! i hi using fun w (hw : w ∈ t') =>
    m.covers_quotient
      (c.src.eval_epic c.amb hw.1.1 hw.2.1 (c.tape (nn hw)))
      (c.tgt.eval_epic c.amb hw.1.2 hw.2.2 (c.tape (nn hw)))
      (h w hw.1.1 hw.1.2 hw.2.1 hw.2.2 _)
  let X := (A.column f).map m.c
  let Y := B.column g
  have ax : X.Regular t.uses s := ((a.regular f).map m.exactC).mono fun _ hw => hw.1
  have by' : Y.Regular t.uses s := (b.regular g).mono fun _ hw => hw.2
  have nat : X.Natural Y t.uses t' i := by
    refine ⟨?_⟩
    intro p u w hp hu le
    have hw := up' hu le
    suffices m.c.Covers (i u) (i w) ((S.slots l).rad p u w f) ((T.slots l).rad p u w g)
      from this.eq.symm
    refine AF.Covers.of_pre ?_ (hi u hu) (c.tgt.eval_epic c.amb hu.1.2 hu.2.2 _)
    have n := c.tape (nn hw)
    rw [c.src.eval_rad c.amb hu.1.1 hp (nn hu) le _ n,c.tgt.eval_rad c.amb hu.1.2 hp (nn hu) le _ n]
    exact (m.covers_wire _).seq (hi w hw)
  obtain ⟨p,hp⟩ := a.infinite.nonempty
  obtain ⟨q,hq,r⟩ := a.infinite.exists_notMem_finset {p}
  have d : p ≠ q := by simpa [eq_comm] using r
  obtain ⟨j,hj,e⟩ := by'.extend ax.toLaws up hp hq d (fun _ hw => hw.1) cof nat
  have iso (u) (hu : u ∈ s) : (j u).IsIso := by
    obtain ⟨w,hw,le⟩ := cof u hu
    have hv := up' hw (show w ≤ w+w-u by linarith)
    exact hj.isIso ax by' hp hq d hu le hw.1 (by rw [e w hw]; exact (hi _ hw).tgt)
      (by rw [e _ hv]; exact (hi _ hv).tgt.monic)
  refine ⟨j,fun hf hg => iso _ ⟨hf,hg⟩,?_,fun hf hg hp le => (hj.rad hp ⟨hf,hg⟩ le).symm⟩
  intro u n hf hg hu
  obtain ⟨w,hw,le⟩ := cof u ⟨hf,hg⟩
  have k := c.tape (nn hw)
  have rad : m.c.Covers (j u) (j w) ((S.slots l).rad p u w f) ((T.slots l).rad p u w g) :=
    ⟨iso _ ⟨hf,hg⟩, iso _ hw.1,(hj.rad hp ⟨hf,hg⟩ le).symm⟩
  refine (AF.Covers.of_post ?_ rad (b.rad_monic hp hg le)).eq
  rw [e w hw, c.src.eval_rad c.amb hf hp hu le n k,c.tgt.eval_rad c.amb hg hp hu le n k]
  exact (m.covers_wire _).seq (hi _ hw)

namespace Moves

variable {a b a' b' : Profile G}

theorem covers_eval (h : S.Moves T l m f g) (hf : (S.slots l).OK w f)
    (hg : (T.slots l).OK w g) (hw : 0 ≤ w) (n : W.OK (t.T w)) :
    m.c.Covers (m.ciso n.inN).hom (S.moveSlot T l m w f g) (S.eval l w f n) (T.eval l w g n) :=
  ⟨(m.ciso _).hom_isIso, h.move.iso hf hg, h.move.eval n hf hg hw⟩

theorem covers_rad (h : S.Moves T l m f g) (c : S.MoveContext T l)
    (hf : (S.slots l).OK u f) (hg : (T.slots l).OK u g) {p} (hp : p ∈ t.uses) (le : u ≤ w) :
    m.c.Covers (S.moveSlot T l m u f g) (S.moveSlot T l m w f g)
      ((S.slots l).rad p u w f) ((T.slots l).rad p u w g) :=
  ⟨h.move.iso hf hg, h.move.iso (c.src.valid.mono hf le) (c.tgt.valid.mono hg le),
    h.move.rad hf hg hp le⟩

theorem covers_res (ha : S.Moves T l m a a') (hb : S.Moves T l m b b')
    (c : S.MoveContext T l) (hg : (S.slots l).GOK u a b) (hg' : (T.slots l).GOK u a' b') :
    m.c.Covers (S.moveSlot T l m u b b') (S.moveSlot T l m u a a')
      ((S.slots l).res u b a) ((T.slots l).res u b' a') := by
  obtain ⟨p,hp⟩ := c.src.valid.infinite.nonempty
  obtain ⟨w,hw⟩ := exists_gt (max b'.mass u)
  obtain ⟨bw,uw⟩ := max_lt_iff.mp hw
  have nw := b'.mass_nonneg.trans bw.le
  refine AF.Covers.of_post ?_ (ha.covers_rad c hg.left hg'.left hp uw.le)
    (c.tgt.valid.rad_monic hp hg'.left uw.le)
  rw [← c.src.valid.rad_res hp hg uw.le,← c.tgt.valid.rad_res hp hg' uw.le]
  have hw := c.src.valid.gmono hg uw.le
  have hw' := c.tgt.valid.gmono hg' uw.le
  refine (hb.covers_rad c hg.right hg'.right hp uw.le).seq (AF.Covers.of_pre ?_
    (hb.covers_eval hw.right hw'.right nw (c.tape nw)) (c.tgt.eval_epic c.amb hw'.right bw _))
  rw [c.src.eval_res c.amb hw nw,c.tgt.eval_res c.amb hw' nw]
  exact ha.covers_eval hw.left hw'.left nw _

theorem covers_inc (ha : S.Moves T l m a a') (hb : S.Moves T l m b b')
    (c : S.MoveContext T l) (hg : (S.slots l).GOK u a b) (hg' : (T.slots l).GOK u a' b') :
    m.c.Covers (S.moveGrade T l m u a b a' b') (S.moveSlot T l m u b b')
      ((S.slots l).inc u a b) ((T.slots l).inc u a' b') :=
  Slots.covers_inc m.exactC (ha.covers_res hb c hg hg')

theorem moveGrade_iso (ha : S.Moves T l m a a') (hb : S.Moves T l m b b')
    (c : S.MoveContext T l) (hg : (S.slots l).GOK u a b) (hg' : (T.slots l).GOK u a' b') :
    (S.moveGrade T l m u a b a' b').IsIso :=
  (ha.covers_inc hb c hg hg').src

end Moves
end OAI.NumberTheory.Langlands.FundamentalCurve.HStage
