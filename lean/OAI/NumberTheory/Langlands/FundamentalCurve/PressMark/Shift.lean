module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Card
public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat

/-!
# Changing width after specialization as a natural isomorphism

Like `Lantern.jet_widen`. Need the actual isomorphism property here,
and across stages.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}

variable [IntervalAPI]

private theorem isIso {A : Arith} {D : Ac} [Abel D] [Measured D]
    {C : Ac} {base : AF C A.B} (gen : base.FormGenerates false)
    {F G : AF A.C D} (f : F.RightExact) (g : G.RightExact)
    (eq : ∀ X [IsBundle X], len D (F X) = len D (G X))
    (pure : ∀ {X Y Z} [IsBundle X] [IsBundle Y] [IsBundle Z]
      {i : Mor X Y} {p : Mor Y Z}, ShortExactA i p → (F.map i).Monic)
    (α : AT F G) (wire : ∀ X, (α.app (base.bundle X).obj).Monic) (X : A.C) :
    (α.app X).IsIso := by
  have bundle (Y : A.C) [IsBundle Y] : (α.app Y).IsIso := by
    obtain ⟨B,C,E,_,_,i,j,q,e,hq⟩ := gen.interval_bundle Y
    have z := (pure e).seq (wire B)
    rw [α.natural] at z
    have b : (α.app C).Epic := by
      rw [(len_faithful D).epic_iff, ← eq C]
      exact (len_faithful D).monic_iff.mp z.of_seq
    have t := b.seq (g.map_epic hq)
    rw [← α.natural] at t
    have r := (len_faithful D).epic_iff.mp t.of_seq
    exact (len_faithful D).isIso_iff.mpr ⟨r.trans (eq Y).symm,r⟩
  obtain ⟨Y,p,hy,hp⟩ := A.cover' X
  have : IsBundle Y := ⟨hy⟩
  obtain ⟨e,l⟩ := f p.exact_ker hp
  obtain ⟨e',l'⟩ := g p.exact_ker hp
  let i := e.cokIso e' l l' (bundle _).iso (bundle _).iso (α.natural _)
  have eq : α.app X = i.hom := by
    apply l.cancel.mp
    exact (α.natural p).trans (e.cokIso_hom e' l l' (bundle _).iso (bundle _).iso (α.natural _)).symm
  rw [eq]
  exact i.hom_isIso

variable {S T : HStage R W}

private theorem shift [TotalKit R] (f : Lantern l s S) (g : Lantern l s T)
    (e : S.ExactJetLaws T l s) (χ : PointFunctor T.H) :
    ∃ p ∈ t.uses, ∀ {w a b}, (T.slots l).GOK w a b → ∀ u, w ≤ u →
      ∀ M, (χ.F.map ((S.jetRad T l s p w u a b).app M)).IsIso := by
  obtain ⟨p,hp,sp⟩ := g.spare χ.point
  refine ⟨p,hp,?_⟩
  intro w a b ok u wu X
  have ok' := g.valid.gmono ok wu
  let i := S.jet T l s w a b
  let j := S.jet T l s u a b
  refine isIso f.horizon.generates
    (i.exactC.rightExact.seq χ.rightExact)
    (j.exactC.rightExact.seq χ.rightExact)
    ?_ ?_ ((S.jetRad T l s p w u a b).post χ.F.toAF) ?_ X
  · intro Y _
    change len _ (χ.F (i.c Y)) = len _ (χ.F (j.c Y))
    rw [χ.rank_bundle, χ.rank_bundle, (e.hasJet ok).rk, (e.hasJet ok').rk]
  · intro _ _ _ _ _ _ _ _ s
    exact (χ.short (i.exactC s)).monic
  · intro Y
    have q := congrArg χ.F.map (e.rad ok hp wu Y)
    rw [AF.map_seq,AF.map_seq] at q
    refine Mor.Monic.of_seq (q.symm ▸ (?_ : (_ ≫ₐ _).Monic))
    apply (χ.F.toAF.map_isIso ((e.hasJet ok).baseIso Y)).monic.seq
    have r := (χ.point.rep.monic_iff _).mp (g.grad_isIso ok wu hp sp).monic
    rw [χ.point.rep_point] at r
    rw [χ.monic_iff, Point.arrow_wl, r, ← Point.tensor]
    rfl

theorem dropped [TotalKit R] [BasedUniqueAPI] [SlotMoverAPI]
    [T2Space G] [SecondCountableTopology G]
    (h : Weather l s) (f : Lantern l s S) (g : Lantern l s T) : Drop S T l s := by
  have e := (h.theory g.widths).exactJet f.horizon g.horizon.toValid
  have m := SlotMoverAPI.mover h.toSlotSetup g.widths f.horizon g.horizon.toValid le_rfl
  refine { e, m with
    payments := ?_
    sat := ?_
    determined := ?_
    width := shift f g e }
  · intro w a b ok X
    have j := e.hasJet ok
    dsimp only
    rw [j.rk, g.valid.rank_grade ok]
    exact ⟨rfl, (j.valid.affine X).trans (add_comm ..)⟩
  · intro w a b ok X p hp
    let k := (e.hasJet ok).based
    exact ⟨k.rational_cut hp, k.sub_sat hp⟩
  · intro w u a b c d α β
    exact BasedUniqueAPI.at_ext _ _ f.horizon.generates

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
