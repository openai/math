module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Tip
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Compare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact

/-! Transferring passive comparison to triple reading identities. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

open Tip

namespace Site
variable {d} (s : d.Site)

def defect₂ (A : d.R.Bundle) (x y z : A.Cut) :=
  gap (s.sp A x ⊓ s.sp A y) (s.sp A z)


theorem defect_iso (A D : d.R.Bundle) (e : IsoA A.obj D.obj) (x y z : A.Cut) :
    s.defect₂ D ((A.map D e.hom).push x) ((A.map D e.hom).push y) ((A.map D e.hom).push z)
    ≤ s.defect₂ A x y z := by
  let x' := s.sp D ((A.map D e.hom).push x)
  let y' := s.sp D ((A.map D e.hom).push y)
  have a (u : A.Cut) :
      (s.red.map e.inv).push (s.sp D ((A.map D e.hom).push u)) ≤ s.sp A u := by
    apply Specialization.push_sp_le
    rw [← Mor.seq_push, ← Bundle.map_seq, e.hom_inv, Bundle.map_aid, Mor.aid_push]
  have b : (s.red.map e.inv).push (x' ⊓ y') ≤ s.sp A x ⊓ s.sp A y :=
    le_inf ((Mor.push_mono _ inf_le_left).trans (a x))
      ((Mor.push_mono _ inf_le_right).trans (a y))
  have l := Mor.push_mono (s.red.map e.hom) b
  rw [← Mor.seq_push, ← AF.map_seq, e.inv_hom, AF.map_aid, Mor.aid_push] at l
  refine (gap_mono_left l _).trans ?_
  exact (gap_anti_right (Specialization.push_sp_le _ _ _ _ _ e.hom le_rfl) _).trans
    (d.R.gap_push ..)

theorem defect_cyl [WindowUp] (A : d.R.Bundle) (e : Tip) (x y z : (sq A).Cut) :
    s.defect₂ (cube A) (e.cyl A x) (e.cyl A y) (e.cyl A z) ≤
      A.rank * s.defect₂ (sq A) x y z := by
  have h := s.defect_iso _ (cube A) (e.iso A.obj) (up _ A x) (up _ A y) (up _ A z)
  rw [e.iso_map] at h
  refine h.trans (le_of_eq ?_)
  unfold defect₂
  rw [s.sp_up, s.sp_up, s.sp_up, ← InfHomClass.map_inf, RankHom.gap_apply, s.left_scale]

variable [WindowUp] [Weave]

def mount (A : d.R.Bundle) (e : Tip) : RankHom (s.Cut A) (s.Cut (sq A)) :=
  match e with
  | mid => s.left A A
  | last => s.right A A

theorem stack (A : d.R.Bundle) (e : Tip) (x y : A.Cut) :
    s.sp (cube A) (e.cyl A (x.tensor y)) =
      s.rect A (sq A) (s.sp A x) (s.mount A e (s.sp A y)) := by
  cases e with
  | mid => rw [Tip.cyl_mid, sp_tensor, s.sp_up]; rfl
  | last => rw [Tip.cyl_last, sp_tensor, s.sp_back]; rfl

theorem gap_mount (A : d.R.Bundle) (e : Tip) (x y z : A.Cut) (u : (sq A).Cut) :
    gap (s.rect A (sq A) (s.sp A x) (s.mount A e (s.sp A y ⊓ s.sp A z)))
        (s.sp (cube A) (e.cyl A u)) ≤
      A.rank * gap (s.rect A A (s.sp A x) (s.sp A y ⊓ s.sp A z)) (s.sp (sq A) u) := by
  have h := s.defect_cyl A e (x.tensor y) (x.tensor z) u
  unfold defect₂ at h
  rw [stack, stack, sp_tensor, sp_tensor, ← rect_inf, ← rect_inf,
     inf_idem, ← InfHomClass.map_inf] at h
  exact h

end Site

variable [WindowUp] [Weave]
variable (m n : d.M) {B C D : Box d.L} {F G : Set d.M}

def rackPanel (e : Tip) (B C : Box d.L) (F : Set d.M) : d.Panel B (sq d.stock) :=
  fun t => (d.site B t).mount d.stock e (d.glowPanel B C F t)

abbrev rack (e : Tip) (B C) (F) :=
  (d.deep B).hit (d.rackPanel e B C F)

theorem rk_rack (e : Tip) (B C F) :
    rk (d.rack e B C F) = d.stock.rank * rk (d.glow B C F) := by
  cases e with
  | mid => exact (d.deep B).rk_left _ d.stock (d.glowPanel B C F)
  | last => exact (d.deep B).rk_right d.stock _ (d.glowPanel B C F)

abbrev toll (B) := d.loss m B d.w (sq d.stock)

theorem loss_rack (e : Tip) (B C F) (x) :
    d.toll m B (e.cyl d.stock x) (d.rack e B C F) ≤
      d.stock.rank * d.loss m B d.w d.stock x (d.glow B C F) :=
  (d.eye_loss m B _ _ (d.rackPanel e B C F) _).le
    ((d.eye_loss m B _ _ (d.glowPanel B C F) _).const_mul d.stock.rank)
    (.of_forall fun _ => .of_forall fun t =>
      (d.site B t).gap_mount d.stock e _ (d.seat C) (d.piece F t.1.2) x)

variable [d.Visible]

theorem focus_triple (h : d.g.Near B C) : Focus (d.toll m B) :=
  d.focus _ _ _ _ (d.fit h) (d.duet_neutral _) (by
    rw [rank_tensor]
    exact mul_pos (d.rank_pos _) (d.rank_pos _))

variable [d.Stable]

theorem match_rack (e : Tip) (h : d.g.Near B C) (hf : MeasurableSet F) :
    Match (d.toll m B) (e.cyl d.stock ((d.reading m B C).cell F)) (d.rack e B C F) := by
  apply (d.reading_match m h hf).map (e.cyl d.stock) _ (d.rank_pos _)
  · intro y; rw [RankHom.rk_apply, cyl_scale]
  · intro y; rw [RankHom.rdist_apply, cyl_scale]
  · exact d.rk_rack ..
  · exact d.loss_rack m e B C F

abbrev edge12 (m : d.M) (B C D F) :=
  mid.extend d.stock ((d.reading m B C).cell F) (d.seat D)

abbrev edge13 (m : d.M) (B C D F) :=
  last.extend d.stock ((d.reading m B D).cell F) (d.seat C)

abbrev edge23 (m : d.M) (B C D F) :=
  (d.seat B).tensor ((d.reading m C D).cell F)

theorem reading_le (h : d.g.Near B C) (F) :
    (d.reading m B C).cell F ≤ d.box d.w B C :=
  (PMeter.cell_le ..).trans (d.reading_carrier m h).le

theorem match_head (h : d.g.Near B C) (D) (hf : MeasurableSet F) :
    Match (d.toll m B) (d.edge12 m B C D F) (d.head B C D F) := by
  rw [edge12, ← mid.extend_cyl d.stock (d.reading_le m h F)]
  unfold box
  rw [extend_mid]
  exact (d.focus_triple m h).match_inf
    (d.match_fixed m B d.w (sq d.stock) (d.fit h) (d.box d.w C D))
    (d.match_rack m mid h hf)

theorem match_tail (h : d.g.Near B D) (C) (hf : MeasurableSet F) :
    Match (d.toll m B) (d.edge13 m B C D F) (d.tail B C D F) := by
  rw [edge13, ← last.extend_cyl d.stock (d.reading_le m h F)]
  unfold box
  rw [extend_last]
  exact (d.focus_triple m h).match_inf
    (d.match_fixed m B d.w (sq d.stock) (d.fit h) (d.box d.w C D))
    (d.match_rack m last h hf)

omit [d.Stable] [d.Visible] in
theorem match_echoReading (h : d.g.Near B C) (D F) :
    Match (d.toll m B) (d.edge23 n B C D F) (d.echoReading n B C D F) :=
  d.match_fixed _ _ _ _ (d.fit h) _

variable (hc : d.g.Close B C) (hd : d.g.Close B D) (h : d.g.Near C D)
include hc hd h

theorem edge_split (hf : MeasurableSet F) (hg : MeasurableSet G) :
    Meter.Binary (d.edge23 n B C D G) (d.edge23 n B C D Gᶜ) (d.edge13 m B C D F) := by
  have cap := d.focus_triple m hc.near
  have a := d.match_tail m hd.near C hf
  have b := d.match_echoReading m n hc.near D
  exact (cap.match_eq
    (cap.match_sup (cap.match_inf a (b G)) (cap.match_inf a (b Gᶜ))) a).mpr
    (d.tail_split n hc hd h hf hg)

theorem edge_enclosure (hf : MeasurableSet F) (hg : MeasurableSet G)
    {U} (u : IsOpen U) (enc : d.Encloses F G U) :
    d.edge13 m B C D F ⊓ d.edge23 n B C D G ≤ d.edge12 m B C D (d.around n U) := by
  have cap := d.focus_triple m hc.near
  exact (cap.match_le
    (cap.match_inf (d.match_tail m hd.near C hf) (d.match_echoReading m n hc.near D G))
    (d.match_head m hc.near D (d.around_meas n u.measurableSet))).mpr
    (d.tail_enclosure n hc hd h hf hg u enc)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
