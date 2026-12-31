module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roll
public import OAI.NumberTheory.Langlands.AG.Wrap
import OAI.NumberTheory.Langlands.AG.Multi
import OAI.NumberTheory.Langlands.AG.GD.Action.Span.Ferry
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Establishing ReelBase
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

private lemma etale_of_factor {k : Type} [Field k] {A B C T U X Y D : Space k}
    {a : A ⟶ T} {b : B ⟶ T} {c : C ⟶ U} {i : A ⟶ B} {j : B ⟶ C} {t : T ⟶ U}
    {f : Y ⟶ A} {x : Y ⟶ X} {g : D ⟶ C} {d : D ⟶ X} {z : X ⟶ T}
    {v : Y ⟶ D} (hp : IsPullback j b c t)
    (ei : Etale i) (e : i ≫ b = a)
    (hy : IsPullback f x a z) (hd : IsPullback g d c (z ≫ t))
    (vg : v ≫ g = f ≫ i ≫ j) (vd : v ≫ d = x) : Etale v := by
  let s := hp.lift g (d ≫ z) (by rw [hd.w, Category.assoc])
  have sj : s ≫ j = g := hp.lift_fst ..
  have sb : s ≫ b = d ≫ z := hp.lift_snd ..
  have hs : IsPullback s d b z :=
    .of_right (by rwa [sj]) sb hp
  have vs : f ≫ i = v ≫ s := by
    apply hp.hom_ext
    · rw [Category.assoc,Category.assoc,sj,vg]
    · rw [Category.assoc,Category.assoc,sb,← Category.assoc v,vd,e,hy.w]
  exact ei.base (.of_bot (by rwa [vd,e]) vs hs)

namespace Eon.Valid

variable {R : Roster} [MarkerAPI R.p R.k R.n R.E] {S : Shape R} {a : ℕ} {q r : Eon}

private lemma lower_valid (h : q.Valid S a) (h' : r.Valid S a) (e : q ≤ r) (i : R.I) :
    (h.lower_equivariant h' e i).span.Valid := by
  constructor
  · exact ClosedImm.of_isIso (𝟙 _)
  let L := h.lower_equivariant h' e i
  let s := L.span
  have bd : marked.MapsBounded (marked.piece R.p R.k R.σ (S.profile i).word a).ι a :=
    marked.mapsBounded_piece
  have mid : MarkRange (S.profile i).word a q.t r.m :=
    ⟨(h.safe i).path,(h.safe i).clutch.trans (m_le e)⟩
  refine etale_of_factor (g := pb.fst .. ≫ pb.fst ..)
    (d := pb.snd ..) (MarkerAPI.atlas_cart bd (h.safe i) (m_le e)).flip
    (MarkerAPI.refine bd (h'.safe i) mid (t_le e)).2.1 ?_
    (pb.isPullback _ (h'.path i)) ?_ ?_ ?_
  · rw [uBranch.lowerOver_project,returnLeg.lower_refl,Category.comp_id]
  · rw [h.path_lower h' e i]
    exact (pb.isPullback ..).paste_horiz (pb.isPullback ..)
  · change s.rel ≫ _ = _
    rw [uBranch.lowerOver_lowerOver, ← Category.assoc,
      GD.Action.Span.rel,pb.lift_fst]
    exact h.lower_fst h' e i
  · exact s.rel_proj

private lemma project_branch (h : q.Valid S a) (i : R.I) : Branch (h.project i) :=
  (MarkerAPI.piece_branch (h.safe i)).base (pb.isPullback ..)

end Eon.Valid

theorem reelBase (R : Roster) [MarkerAPI R.p R.k R.n R.E] [WrapAPI R.k]
    [ColorAPI R] : ReelBase R where
  branch := Eon.Valid.project_branch
  clear h i := ColorAPI.clear (h.project_branch i) _
  closed h i := palette.closed_cap (h.project_branch i)
  exists_roll {S a q r} h h' e i {α β} _ _ c := by
    obtain ⟨u,hu⟩ := GD.Action.Span.exists_ferry _ (h.lower_valid h' e i)
      (h.project_branch i) (h'.project_branch i) c
    exact ⟨Reed.mapOfAction hu.equivariant,fun _ hA => hu.picked hA⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
