module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Point.Law
public import OAI.NumberTheory.Langlands.WireRealization
import OAI.NumberTheory.Langlands.ModelProperties
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.IsSylv.SylvRealize
import OAI.NumberTheory.Langlands.RawPP.Length.FreeLength
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.ModelA.Pair
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Point laws yield an independent wire system

We apply Sylvester rank realization. By right exactness in ranks, the free pp system
has all its predicates expressible as ordinary kernel conditions. By tensor scaling
on ranks we can give it cylinders commuting with pp operations. Finally the joint
kernel law says rectangles have the right rank.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Point

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {X Y Z : R.C} {p : R.C → ℝ} (S : RankPP R.C ℝ)

/-- A free system realizing the rank function. -/
structure Witness (p : R.C → ℝ) : Prop extends Law p where
  free : S.Free
  rank {X Y : R.C} (f : Mor X Y) : S.len.rank f = rkArrow p f

namespace Witness

variable {S} (h : Witness S p)
include h

theorem top (X : R.C) : S.len (⊤ : S.pred X) = p X := by
  rw [← h.id X, ← h.rank, RawPP.Length.rank, PP.map_aid]

theorem ker_len (f : Mor X Y) : S.len (S.pre f ⊥) = nullity p f := by
  rw [nullity, ← h.rank, ← h.top, S.len.add f ⊤, top_inf_eq, RawPP.Length.rank,
    add_sub_cancel_right]

theorem range {f : Mor X Y} {g : Mor Y Z} (e : ExactA f g) (hg : g.Epic) :
    S.map f ⊤ = S.pre g ⊥ := by
  have u : S.map f ⊤ ≤ S.pre g ⊥ := by
    rw [S.map_le_iff,← S.pre_seq,e.seq_eq_zero,S.pre_zero]
  have v : S.len.rank f = S.len (S.pre g ⊥) := by
    rw [h.rank,h.ker_len,nullity,h.epic g hg]
    exact h.right f g e hg
  by_contra n
  exact (S.strict (lt_of_le_of_ne u n)).ne v

theorem ker (A : S.pred X) : ∃ (Y : R.C) (f : Mor X Y), S.pre f ⊥ = A := by
  obtain ⟨Y,Z,f,g,rfl⟩ := h.free A
  rw [RawPP.ppair,h.range g.exact_range g.range.proj_epic,← S.pre_seq]
  exact ⟨_,_,rfl⟩

theorem rank_wr (f : Mor X Y) (Z : R.C) :
    S.len.rank (f ▷ₐ Z) = p Z * S.len.rank f := by
  have e := R.rightExact_right Z f.exact_range f.range.proj_epic
  rw [h.rank,h.rank]
  refine (h.right _ _ e.1 e.2).trans ?_
  change p (_ ⊗ₒ Z) - p (_ ⊗ₒ Z) = _
  rw [h.mul,h.mul,← sub_mul,mul_comm]; rfl

theorem cylinders : ∃ T : TensorPP S.toRawPP,
    ∀ {X} (Y) (A : S.pred X), S.len (T.cyl Y A) = p Y * S.len A := by
  choose C e using fun (Y : R.C) =>
    S.len.exists_hom_of_rank_mul (S.pull (tRight Y)).len (S.pull (tRight Y)).strict h.free
      (p Y) (fun f => h.rank_wr f Y)
  let c (Y : R.C) {X} (A : S.pred X) : S.pred (X ⊗ₒ Y) := C Y A
  have k {X X'} (f : Mor X X') (Y : R.C) :
      c Y (S.pre f ⊥) = S.pre (f ▷ₐ Y) ⊥ :=
    ((C Y).app_pre ..).trans (by rw [(C Y).app_bot]; rfl)
  have mi {X X' Y Y' : R.C} (f : Mor X X') (g : Mor Y Y')
      (i : IsoA X Y) (j : IsoA X' Y') (n : f ≫ₐ j.hom = i.hom ≫ₐ g) :
      S.map i.hom (S.pre f ⊥) = S.pre g ⊥ := by
    rw [← S.pre_hom_bot j,← S.pre_seq,n,S.pre_seq,S.map_hom,S.pre_inv_hom]
  refine ⟨⟨c,fun Y => (C Y).app_top,fun Y => (C Y).app_bot,fun Y => (C Y).app_sup,
    fun Y => (C Y).app_inf,fun Y => (C Y).app_map,fun Y => (C Y).app_pre,?_,?_,?_⟩,
    fun Y A => e Y A⟩
  · intro X Y Y' g A
    obtain ⟨X',f,rfl⟩ := h.ker A
    rw [k,k,S.map_le_iff,← S.pre_seq,wl_seq_wr,← wr_seq_wl f g,S.pre_seq]
    exact S.pre_mono _ bot_le
  · intro X A Y Z
    obtain ⟨X',f,rfl⟩ := h.ker A
    rw [k,k,k]
    apply mi _ _ _ (tAssoc ..)
    simpa only [tMap_aid] using tAssoc_nat f (aid Y) (aid Z)
  · intro X A
    obtain ⟨X',f,rfl⟩ := h.ker A
    rw [k]
    exact mi _ _ _ _ (tRUnit_nat f)

theorem rect (T : TensorPP S.toRawPP) (A : S.pred X) (B : S.pred Y) :
    S.len (T.rect A B) = S.len A * S.len B := by
  have j {X Y Z} (u : Mor X Y) (v : Mor X Z) :
      S.pre u ⊥ ⊓ S.pre v ⊥ = S.pre (bip.lift u v) ⊥ := by simp [pp_chase]
  obtain ⟨X',f,rfl⟩ := h.ker A
  obtain ⟨Y',g,rfl⟩ := h.ker B
  rw [TensorPP.rect,T.cyl_pre,T.lcyl_pre,T.cyl_bot,T.lcyl_bot,j,
    h.ker_len,h.ker_len,h.ker_len,h.joint]

end Witness

theorem Law.witness [IsSylv.Realization.{0}] (h : Law p) :
    ∃ W : WireSys R.C, W.Independent ∧ Witness W.toRankPP p := by
  obtain ⟨S,a,b⟩ := h.sylv.exists_rep
  have w : Witness S p := ⟨h,a,b⟩
  obtain ⟨T,t⟩ := w.cylinders
  refine ⟨⟨S,T,?_,?_⟩, ⟨w.rect T⟩, w⟩
  · rw [w.top,h.bundle,R.rk_unit]
  · intro Y X A
    rw [t,w.top,mul_comm]

theorem Law.realize [IsSylv.Realization.{0}] [HasWireRealizations.{0}] (h : Law p) :
    ∃ x : Point R, x.coord = p := by
  obtain ⟨W,_,w⟩ := h.witness
  obtain ⟨D,_,_,_,_,F,e,-⟩ := W.exists_wire_realization
  have ar {X Y} (f : Mor X Y) : (len D).rk (F.map f) = rkArrow p f := by
    have a := e.rk_app (W.map f ⊤)
    rw [e.app_map,e.app_top] at a
    change (len D).sb ((F.map f).push ⊤) = W.len.rank f at a
    rw [(F.map f).push_top,w.rank] at a
    exact a
  have obj (X) : len D (F X) = p X := by
    simpa only [F.map_aid,(len D).rk_aid,h.id] using ar (aid X)
  have : QLinear D := F.qLinear_target
  have hr : F.toAF.RightExact := by
    intro X Y Z f g u v
    constructor
    · exact (len_faithful D).exact_of_rk_add (by rw [← F.map_seq,u.seq_eq_zero,F.map_zero])
        (by rw [ar,ar,h.right f g u v,h.epic g v,obj,sub_add_cancel])
    · exact (len_faithful D).epic_of_rk (by rw [ar,h.epic g v,obj])
  let P : PointFunctor R := {
    D := D
    F := F
    rightExact := hr
    rank_bundle X _ := (obj X).trans (h.bundle X) }
  exact ⟨P.point, funext obj⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Point
