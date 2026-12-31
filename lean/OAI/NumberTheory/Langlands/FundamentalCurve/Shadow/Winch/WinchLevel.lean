module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch.WinchInterval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpAPI
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedEmb

/-!
# Strict winch on levels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
open ArithmeticIntersections Arith Transverse
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable (L : T.Level) {X Y Z S : B.R.N}

def rail : TFun B.R.N L.H.StrictCat :=
  (L.horiz false).F.seq L.H.strictClass.inclT

theorem size (X : B.R.N) : mass (rail L X) = len _ X :=
  L.wire_rank _

def cable (X S : B.R.N) :
    IsoA (rail L X ⊗ₒ rail L S) (rail L (X ⊗ₒ S)) :=
  L.H.strictClass.incl.iso (L.wireMul X S)

theorem hoist [B.Valid] [BaseStrongAPI] [BaseStrongOpAPI] :
    Hoist (rail L) (len _) where
  size := size L
  strong := BaseStrongAPI.strong _
  dual := BaseStrongOpAPI.strong _

section
variable [ResolutionAPI false]

private theorem valid : (L.horiz false).Valid false :=
  L.D.sub.horiz_valid false (by simp)

theorem fit (H : Hoist (rail L) (len _)) (A : L.H.Bundle)
    (m : A.rank = len _ X) : ∃ W : B.R.N, len _ W = 1 ∧ L.FitsWire A X W := by
  obtain ⟨Y,h⟩ := (valid L).generates.interval A.form
  obtain ⟨K,i,p,hi,hp⟩ := board h
  obtain ⟨W,hw,⟨e⟩⟩ := H.fit (X := Y) (Y := X) hi hp m
  let t := e.trans (cable L X W)
  exact ⟨W,hw,L.H.strictClass.gen.iso t,t.hom.property,t.inv.property⟩

omit [ResolutionAPI false] in
theorem cutSize (U : (L.wire X).Cut) :
    B.R.rank (L.liftCut U).obj = L.H.rank U.obj :=
  ((L.horiz false).realize.rank_cut U).trans ((L.horiz false).realize.rank_eq _)

theorem cutRat (U : (L.wire X).Cut) :
    (B.R.ofNG X).Rational (L.liftCut U) ↔ (L.wire X).Rational U := by
  have k : (B.R.ofNG X).d (L.liftCut U) = (L.wire X).d U :=
    (L.horiz false).realize.d_cut (valid L).cutExact U
  rw [← Bundle.d_ne_bot, ← Bundle.d_ne_bot,k]

theorem cut_ok (U : (L.wire X).Cut) (h : (L.wire X).Rational U) :
    L.WireCut (L.liftCut U) :=
  ⟨(cutRat L U).mpr h, (L.mem_range_liftCut_iff _).mp ⟨_,rfl⟩⟩

end

def request (Y Z : B.R.N) (U : (L.wire X).Cut) (h : (L.wire X).Rational U)
    (m : L.H.rank U.obj = len _ Y)
    (n : len _ X = len _ Y + len _ Z) : Request (rail L) X Y Z :=
  have s : mass (rail L X) = mass (aboard h.subbundle) + mass (aboard h.quotBundle) :=
    L.H.rank_exact U.short
  have y : mass (aboard h.subbundle) = mass (rail L Y) := m.trans (size _ _).symm
  { A := aboard h.subbundle
    B := aboard h.quotBundle
    i := take h
    p := drop h
    zero := Subtype.ext U.incl_proj
    left := (edges h).1
    right := (edges h).2
    ml := y
    mr := by
      rw [size,n,y,size] at s
      rw [size,add_left_cancel s]
    ms := s }



private abbrev coreMul (X S : B.R.N) := ((L.horiz false).F.seq L.H.genT).mul X S

private theorem mul_map :
    L.H.strictClass.gen.map (cable L X S).hom = (coreMul L X S).hom := by
  exact (Mor.aid_seq (L.H.gen.map (L.wireMul X S).hom)).symm


theorem cylinder (U : (L.wire X).Cut) (h : (L.wire X).Rational U) (S : B.R.N) :
    L.liftCut (X := X ⊗ₒ S)
      (L.H.strictClass.gen.map
        (((take h) ▷ₐ rail L S) ≫ₐ (cable L X S).hom)).range =
      (L.liftCut U).tensor ⊤ := by
  erw [AF.map_seq,mul_map,Mor.range_seq]
  have e : (L.H.strictClass.gen.map ((take h) ▷ₐ rail L S)).range =
      (tRight (L.wire S).gen).sub U := rfl
  rw [e,Sb.tensor_top]
  refine Eq.trans ?_ (B.R.wires_cyl _ S)
  exact (L.horiz false).realize.emb.app_cyl S U


end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Winch
