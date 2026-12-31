module

import OAI.NumberTheory.Langlands.CutWindow
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Shadow.Mix
public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.WindowRect
import OAI.NumberTheory.Langlands.RankPP.Window.Rect.WindowCutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMap
import OAI.NumberTheory.Langlands.PortLen

/-!
# Horizontal pane lift, vertical generic lift

Rank rectangle for test elements via a zone splitting. Horizontal elements
are finite lattice combinations in a window; choose the splitting large
enough to lift all their generic operands. Vertical elements live on one
wire on the other side and are specialized as wholes. Thus compare the
mixed rectangle and apply SpCyl.
-/

public section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith Packet _root_.MeasureTheory

section

variable {R : Arith} {v : R.Place} [SpCylAPI]
    (s : Specialization v) [s.Good] (a b : ℝ)
    {A B D : R.Bundle}

private lemma mixed_len (x : Sb (v.reduce a b A.obj)) (y : B.Cut) :
    v.len (v.lft a b A B x ⊓ v.rgt a b A B (s.sp a b B y)).obj =
      v.len x.obj * rk y := by
  have k := (SpCylAPI.family s a b B A).right
  rw [inf_comm,← v.integral_len (k.isLocal.of_monic (Sb.incl_monic _)),
      ← v.integral_len ((v.isLocal_reduce ..).of_monic x.incl_monic),
      mul_comm,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => k.len_inf e y x)

open scoped Ac

omit [SpCylAPI] in
private lemma len_push {X Y : R.C} (f : IsoA X Y) (x : Sb X) :
    v.len (f.hom.push x).obj = v.len x.obj :=
  (v.len_iso ((x.incl_monic.seq f.hom_monic).iso (Sb.incl_monic _) (by
    rw [Mor.range_seq,Sb.range_incl,Sb.range_incl]))).symm

open Bundle

private lemma pane_mixed (i : IsoA (A.inB ⊗ₒ B.inB) D.inB) {m n : Mat}
    (x : (v.pane a b A).pred m) (y : B.arrayPP.pred n) :
    (v.pane a b D).len ((v.pane a b D).rect
      (v.panePort a b (packL i) x)
      (v.panePort a b (packR i) (s.paneSp a b B y))) =
      (v.pane a b A).len x * B.arrayRank y := by
  change v.len (v.paneCut a b D _ ((v.pane a b D).rect
      (v.panePort a b (packL i) x)
      (v.panePort a b (packR i) (s.paneSp a b B y)))).obj = _
  rw [v.pane_rect]
  refine (len_push ((v.reduce a b).iso (R.obj.iso (packIso i m n))) _).trans ?_
  exact mixed_len s a b _ y

end

namespace BlochKato.Spines.Shadow

open scoped Pointwise

variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]

private lemma rect_len [SpCylAPI] (d : ℝ) {z : Set Wire} (c : M.Split z) {m n : Mat}
    (p : (M.window s 0 d).dst.pred m) (q : M.space.pred n)
    (hp : ∃ x, v.panePort 0 d c.inl x = p)
    (hq : ∃ y, c.inr.arrayPP y = M.rep q) :
    let ω := M.window s 0 d
    ω.dst.len (ω.dst.rect p (ω.sp q)) = ω.dst.len p * M.space.len q := by
  obtain ⟨x,rfl⟩ := hp
  obtain ⟨y,k⟩ := hq
  change (v.pane 0 d M.hub).len
    ((v.pane 0 d M.hub).rect _ (s.paneSp 0 d M.hub (M.rep q))) =
    (v.pane 0 d M.hub).len _ * _
  rw [← M.quality.len_rep,← k,s.paneSp_port]
  refine (pane_mixed s 0 d c.iso x y).trans ?_
  unfold Mega.Split.inl Mega.Split.inr
  rw [v.panePort_len_mk 0 d c.right, Port.arrayRank_mk, c.sideR.rank, mul_one]
  congr 1
  exact ((congrArg (c.right.arrayRank y * ·) c.sideL.rank).trans (mul_one _)).symm

private def Lifts (P : Pack) (d : ℝ) (Y : Cut (M.window s 0 d).dst) : Prop :=
  ∃ t : Set Wire, Local t ∧ P.wire ∉ t ∧
    ∀ z, t ⊆ z → ∀ c : M.Split z, ∃ x, Cut.map (v.panePort 0 d c.inl) x = Y

variable {P : Pack} {X : Cut M.space}

private lemma lifts_cut (a : Apart X P.wire) (d : ℝ) :
    Lifts M s P d ((M.window s 0 d).cut X) := by
  obtain ⟨t,h,k,n⟩ := apart_wire.mp a
  refine ⟨t,h,n,fun z tz c => ?_⟩
  let e := Frame.keys X.keys
  let q := Cut.shadow e X
  obtain ⟨x,r⟩ := c.sideL.rep q h tz (k.shadow h e)
  refine ⟨Cut.place e (s.paneSp 0 d c.left x),?_⟩
  have eq : Cut.place e q = X :=
    Cut.place_shadow (show X.In e.range by rw [Frame.range_keys]; exact X.in_keys)
  rw [Cut.map_place,← s.paneSp_port,Mega.Split.inl,r]
  exact ((M.window s 0 d).cut_place e q).symm.trans (congrArg _ eq)

private lemma lifts_safe (a : Apart X P.wire) (d : ℝ) {Y}
    (safe : Safe P X (M.window s 0 d) (depths M s d X) Y) :
    Lifts M s P d Y := by
  induction safe with
  | cut _ ap => exact lifts_cut M s ap d
  | @depth h _ _ =>
    obtain ⟨t,k,n,r⟩ := lifts_cut M s a d
    refine ⟨t,k,n,fun z tz c => ?_⟩
    obtain ⟨x,hx⟩ := r z tz c
    refine ⟨x ⊗ᵤ Cut.place (Frame.single 0) ((v.scalarLat c.left h).peek 0 d),?_⟩
    erw [Cut.map_tensor,hx,Cut.map_place,v.panePort_peek,c.inl.lat_scalar]
    rfl
  | inf _ _ i j =>
    obtain ⟨t,h,n,k⟩ := i
    obtain ⟨u,h',n',k'⟩ := j
    refine ⟨_,h.union h',by simp [n,n'],fun z inc c => ?_⟩
    obtain ⟨x,rfl⟩ := k z (Set.union_subset_iff.mp inc).1 c
    obtain ⟨x',rfl⟩ := k' z (Set.union_subset_iff.mp inc).2 c
    exact ⟨_, Cut.map_inf _ x x'⟩
  | sup _ _ i j =>
    obtain ⟨t,h,n,k⟩ := i
    obtain ⟨u,h',n',k'⟩ := j
    refine ⟨_,h.union h',by simp [n,n'],fun z inc c => ?_⟩
    obtain ⟨x,rfl⟩ := k z (Set.union_subset_iff.mp inc).1 c
    obtain ⟨x',rfl⟩ := k' z (Set.union_subset_iff.mp inc).2 c
    exact ⟨_, Cut.map_sup _ x x'⟩

lemma mix [SpCylAPI] : Mix M s where
  rect d := RankPP.Window.Rect.cut_tensor (M.window_rect s 0 d)
  rank {d P A Q} a bare support {Y} safe := by
    let w := M.window s 0 d
    let e := Frame.keys A.keys
    let f := Frame.keys Q.keys
    let p := Cut.shadow e Y
    let q := Cut.shadow f Q
    have pe : Cut.place e p = Y :=
      Cut.place_shadow ((w.in_cut (show A.In e.range by rw [Frame.range_keys]; exact A.in_keys)).of_le
        (horizontal safe))
    have qf : Cut.place f q = Q :=
      Cut.place_shadow (show Q.In f.range by rw [Frame.range_keys]; exact Q.in_keys)
    have wt := Local.singleton P.wire
    have direct : DirectKeys e.range f.range := by
      rw [Frame.range_keys,Frame.range_keys]
      exact ((apart_singleton.mpr a).of_support wt support).directKeys bare
    rw [← pe,← qf, Obs.cut_place,Cut.tensor_place_of direct,
      Cut.rk_place,Cut.rk_place,Cut.rk_place]
    obtain ⟨t,h,n,k⟩ := lifts_safe M s a d safe
    obtain ⟨z,hz,hc,tz,wz⟩ := exists_zone h wt (by simpa)
    obtain ⟨c⟩ := M.quality.split hz hc
    obtain ⟨x,r⟩ := k z tz c
    exact rect_len M s d c p q
      ⟨Cut.shadow e x, by rw [← Cut.shadow_map,r]⟩
      (c.sideR.rep q wt wz (support.shadow wt f))

end BlochKato.Spines.Shadow
end OAI.NumberTheory.Langlands
