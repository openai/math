module

import OAI.NumberTheory.Langlands.Ratio
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Through
public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.Spare
public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetSpectator
public import OAI.NumberTheory.Langlands.PointInterval
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotEstimates
public import OAI.NumberTheory.Langlands.SlotsSetup
import OAI.NumberTheory.Langlands.FundamentalCurve.Slots.Grade
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ExactA.CokIsoSquare
import OAI.NumberTheory.Langlands.AFExact

/-!
# Horizontal lanterns and width independence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
variable [Ambient R] {W : WireClass R} {S : HStage R W}

/-- Horizontal stage with necessary jet machinery. -/
structure Lantern (l : t.Label G) (s : Sample P G) (S : HStage R W) : Prop extends
    S.ExactJetLaws S l s where
  est : SlotEstimates l s
  horizon : S.Horizontal s
  widths : W.HasTape t

namespace Lantern

variable (h : Lantern l s S) {a b : Profile G} {w u : ℝ}
include h

theorem valid : (S.slots l).Valid := h.slots.valid.toValid

omit h in
private theorem equal_through {A : Arith} {D : Ac} [Abel D] [Measured D] [IntervalAPI]
    {C : Ac} {base : AF C A.B} (gen : base.FormGenerates false)
    {F G : AF A.C D} (f : F.RightExact) (g : G.RightExact)
    (eq : ∀ X [IsBundle X], len D (F X) = len D (G X))
    (pure : ∀ {X Y Z} [IsBundle X] [IsBundle Y] [IsBundle Z]
      {i : Mor X Y} {p : Mor Y Z}, ShortExactA i p → (F.map i).Monic)
    (α : AT F G) (wire : ∀ X, (α.app (base.bundle X).obj).Monic) (X : A.C) :
    len D (F X) = len D (G X) := by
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
  exact (len D).iso (e.cokIso e' l l' (bundle _).iso (bundle _).iso (α.natural _))

variable [TotalKit R]

theorem spare (x : Point S.H) : ∃ p ∈ t.uses, Point.Spare S.realize.toMap x (P.place p) := by
  obtain ⟨p,hp,_⟩ := h.est.setup.tape.exists_large 0
  obtain ⟨q,hq,n⟩ := h.est.setup.tape.exists_other p
  rcases Point.spare_or S.realize.toMap x (h.est.setup.tape.places.coprime hq hp n) with e|e
  · exact ⟨q,hq,e⟩
  · exact ⟨p,hp,e⟩

theorem rad_isIso (ok : (S.slots l).OK w b) (wu : w ≤ u) {p} (hp : p ∈ t.uses)
    {x : Point S.H} (sp : Point.Spare S.realize.toMap x (P.place p)) :
    (x.rep.F.map ((S.slots l).rad p w u b)).IsIso := by
  have ok' := h.valid.mono ok wu
  refine sp.map_isIso _ (h.est.ambient.valid.sharp hp (S.slotOK_ambient _ ok) wu)
    (h.slots.valid.compare_iso ok).iso (h.slots.valid.compare_iso ok').iso
    (h.slots.valid.compare_rad hp ok wu) ?_
  rw [x.apply_bundle,x.apply_bundle,h.valid.rk_slot ok,h.valid.rk_slot ok']

theorem grad_isIso (ok : (S.slots l).GOK w a b) (wu : w ≤ u) {p} (hp : p ∈ t.uses)
    {x : Point S.H} (sp : Point.Spare S.realize.toMap x (P.place p)) :
    (x.rep.F.map ((S.slots l).grad p w u a b)).IsIso := by
  have e := (x.rep.short (h.valid.inc_short ok)).monic.seq (h.rad_isIso ok.right wu hp sp).monic
  rw [← AF.map_seq, ← h.valid.grad_inc hp ok wu, AF.map_seq] at e
  refine e.of_seq.isIso ?_
  rw [x.rep.epic_iff,(x.rep.monic_iff _).mp e.of_seq,x.rep_point,
    x.apply_bundle,x.apply_bundle,h.valid.rk_grade ok,h.valid.rk_grade (h.valid.gmono ok wu)]

variable [IntervalAPI]

theorem jet_widen (ok : (S.slots l).GOK w a b) (wu : w ≤ u)
    (x : Point S.H) (X : S.H.C) :
    x ((S.jet S l s w a b).c X) = x ((S.jet S l s u a b).c X) := by
  let i := S.jet S l s w a b
  let j := S.jet S l s u a b
  have ok' := h.valid.gmono ok wu
  obtain ⟨p,hp,sp⟩ := h.spare x
  rw [← x.len_rep,← x.len_rep]
  refine equal_through h.horizon.generates
    (i.exactC.rightExact.seq x.rep.rightExact)
    (j.exactC.rightExact.seq x.rep.rightExact)
    ?_ ?_ ((S.jetRad S l s p w u a b).post x.rep.F.toAF) ?_ X
  · intro Y _
    change len _ (x.rep.F (i.c Y)) = len _ (x.rep.F (j.c Y))
    rw [x.rep.rank_bundle,x.rep.rank_bundle,(h.hasJet ok).rk,(h.hasJet ok').rk]
  · intro _ _ _ _ _ _ _ _ e
    exact (x.rep.short (i.exactC e)).monic
  · intro Y
    have q := congrArg x.rep.F.map (h.rad ok hp wu Y)
    rw [AF.map_seq,AF.map_seq] at q
    refine Mor.Monic.of_seq (q.symm ▸ (?_ : (_ ≫ₐ _).Monic))
    apply (x.rep.F.toAF.map_isIso ((h.hasJet ok).baseIso Y)).monic.seq
    have r := (x.rep.monic_iff _).mp (h.grad_isIso ok wu hp sp).monic
    rw [x.rep.monic_iff, Point.arrow_wl, r, ← Point.tensor]
    rfl

omit [IntervalAPI] [TotalKit R] in
theorem mult_pos : 0 < t.mult := h.valid.mult_pos

omit [IntervalAPI] [TotalKit R] h in
theorem broad (ok : (S.slots l).GOK w a b) : (S.slots l).GOK (b.mass+1) a b := by
  have one (f : Profile G) (o : S.SlotOK l w f) (le : f ≤ b) : S.SlotOK l (b.mass+1) f :=
    ⟨⟨o.toFirm,.inl ((Profile.mass_le_mass le).trans_lt (lt_add_of_pos_right _ one_pos))⟩,o.scope⟩
  exact ⟨one _ ok.left ok.le,one _ ok.right le_rfl,ok.le⟩

theorem width (ok : (S.slots l).GOK w a b) (x : Point S.H) (X) :
    t.mult * S.through S l s x a b X = x ((S.jet S l s w a b).c X) := by
  rw [HStage.through, mul_div_cancel₀ _ h.mult_pos.ne']
  rcases le_total w (b.mass+1) with d|d
  · exact (h.jet_widen ok d x X).symm
  exact h.jet_widen (broad ok) d x X

theorem through_eq (ok : (S.slots l).GOK w a b) (x : Point S.H) :
    S.through S l s x a b = fun X => x ((S.jet S l s w a b).c X) / t.mult :=
  funext fun X => by rw [← h.width ok,mul_div_cancel_left₀ _ h.mult_pos.ne']

omit [IntervalAPI] [TotalKit R] in
theorem probe (ok : (S.slots l).GOK w a b) (x : Point S.H) :
    IsProbe (S.through S l s x a b) (b.mass - a.mass) := by
  have q := (h.hasJet (broad ok)).probe x.probe
  refine ⟨q.read.div h.mult_pos.le, fun X _ => ?_⟩
  rw [HStage.through,q.bundle,one_mul,mul_assoc,mul_div_cancel_left₀ _ h.mult_pos.ne']

omit [TotalKit R] in
theorem spectator_through (ok : (S.slots l).GOK w a b) (x : Point S.H) :
    Spectator (S.through S l s x a b) := by
  intro X B _
  have q := h.jet_spectator h.horizon.toValid (broad ok) x.read x.spectator X B
  dsimp only at q
  rw [HStage.through,HStage.through,q,div_mul_eq_mul_div]

end Lantern
end OAI.NumberTheory.Langlands.FundamentalCurve
