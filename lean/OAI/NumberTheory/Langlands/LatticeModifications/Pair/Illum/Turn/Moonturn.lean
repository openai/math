module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shade
public import OAI.NumberTheory.Langlands.Stored.MatchMove
import OAI.NumberTheory.Langlands.Stock.Pull
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.SplitExact

/-! # All turns of a packet value can be read on its matrix -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Turn
section
variable {I : Type} (M : Machine I) (i : I)
variable {m r} (j : (M.bench i).s.MatchMove m r)

theorem represents (p : Pkt (M.N i) Grade) :
    ∃ f : Mat (M.R i) (M.bench i).A p p, M.fire i f = (j.iso _).hom := by
  refine ⟨.rows (fun i => i) (fun _ => Ent.ofEq _ _ rfl (j.iso _).hom),?_⟩
  let B := M.bench i
  have eq {X Y} (f : Mor X Y) := (j.square _ (B.s.supports_passive _ f)).trans
    (congrArg ((j.iso X).hom ≫ₐ ·) (B.s.move_passive _ _))
  have wr (X Y) : (M.bench i).A.wr (j.iso X).hom Y = (j.iso _).hom := by
    apply (B.F.map_isIso (tBraid X Y).hom_isIso).cancel_right.mp
    rw [(M.bench i).A.wr_braid, j.wl]
    exact eq _
  apply (B.F.mapBipro (M.wireBipro i p)).ext_out
  intro k
  change (M.bench i).F.map (M.into i p k) ≫ₐ _ = _
  rw [M.into_fire_rows,Ent.eval,Ent.ofEq,Car.act_regrade,Car.act_pure,wr]
  exact (eq (M.into i p k)).symm


end

variable {I : Type} {f : Starlight} {m : f.records I}
local notation "M" => Years.machine (f.years I) m

theorem annual (i : I) (p : Pkt ((M).N i) Grade) (motion : f.T.Move)
    (s : Sb (C := f.W.C) (f.B.F ((M).wire i p))) :
    ∃ g : Mat ((M).R i) f.B.A p p,
      ((M).fire i g).IsIso ∧
      Mor.push (C := f.W.C) ((M).fire i g) s =
        (f.W.ctrl.run motion).wireSb (X := f.t.contract _) s := by
  let X := (M).wire i p
  obtain ⟨a,k⟩ : ∃ a : Mor (C := f.W.C) (f.B.F X) (f.B.F X), a.range = s := by
    obtain ⟨w,d⟩ := Stock.Sound.split (W := f.W) s.proj s.proj_epic
    obtain ⟨r,hr,_⟩ := s.short.left_of_right_split w d
    have re : r.Epic := Mor.epic_of_cancel fun i j e => by
      have k := congrArg (s.incl ≫ₐ ·) e
      simpa only [← Mor.seq_assoc,hr,Mor.aid_seq] using k
    exact ⟨r ≫ₐ s.incl,(re.range_seq _).trans s.range_incl⟩
  obtain ⟨r,tiny,q⟩ := f.B.s.exists_tiny (X := X) (Y := X) a
  obtain ⟨j⟩ := f.B.s.exists_matchMove motion tiny
  obtain ⟨g,e⟩ := represents M i j p
  refine ⟨g,?_⟩
  rw [e]
  refine ⟨IsoA.hom_isIso _,?_⟩
  rw [← k, ← Mor.range_seq,j.square a q,(IsoA.hom_epic _).range_seq]
  erw [f.W.pull_move]
  conv_rhs => rw [← Mor.push_top, RawPP.Hom.wireSb_push,RawPP.Hom.wireSb_top,Mor.push_top]
  rfl

open DG
variable {F : Face} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {O : Objective (f.years I) U F m}
local notation "Q" => UFrame.ranked U (fun _ => f.W.C)

lemma tranquil (R : f.Roll U) (g : Focus O) (x p h)
    (s : ∀ i, Sb (f.W.F ((g.full x p h).rep i))) :
  let X := g.full x p h
  let q := (Q).sub (R.stock.F X) s
  ∀ (_ : ∀ a : MX M (O.fol.box x p) (O.fol.box x p), (g.l.read h h a).push q ≤ q),
    R.stock.ctrl.Supports ⊥ (X := X) q := by
  intro X q v
  suffices ∀ y, (R.ctrl.run y).wireSb (X := X) q = q from
    fun {m n} _ => (this m).trans (this n).symm
  intro y
  obtain ⟨y,rfl⟩ := U.cls_surjective y
  choose k iso sq using fun i => annual i ((O.fol.box x p) i) (y i) (s i)
  let a : MX M (O.fol.box x p) (O.fol.box x p) := fun i _ => k i
  let Z := R.stock.F X
  let d : ∀ i, Mor (Z.rep i) (Z.rep i) := fun i => (M).fire i (k i)
  let b := (Q).map Z Z d
  have bi : b.IsIso := (Q).map_isIso _ _ (Filter.Eventually.of_forall iso)
  apply Eq.trans _ (show b.push q = q from (len_faithful _).sb_eq (v a)
    (Length.sb_push_monic _ bi.monic q))
  refine (R.move_sub y X s).trans ((Q).sub_congr _ (fun i => (sq i).symm) |>.trans ?_)
  exact (Q).sub_push Z Z d s

end Turn

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
