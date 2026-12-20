/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Take

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Take
variable (t : Take F ξ ε)
  {a : Slot} {x y : ℝˢ} {u v : ℝ}

lemma tail_ui (ha : Sector ξ ε a) (hx : HasSt x u) (hy : HasSt y v) :
    (t.wave a x).unitPt.UITail (t.wave a y).unitPt := by
  intro k p inf
  let f := (t.wave a x).unitPt.tail (t.wave a y).unitPt
  let σ := Real.sqrt 2 * |u-v|
  have s (b) : HasSt (f (z.main.G.ofReal b)) (Normal.tail σ b) := t.tail ha hx hy b
  have l (b) : f (-k) ≤ f (z.main.G.ofReal b) :=
    Arena.Pt.tail_mono _ _ _ _ le_rfl le_rfl (by trop only [p,inf])
  have n : 0 ≤ f (-k) := by unfold f; trop
  change f (-k) ≺ 1
  have d := has_sts (show f (-k) ≼ 1 by trop only [l 0,n,s 0])
  by_contra j
  have a : 0 < sts (f (-k)) := (HasSt.zero.lt d).mpr (by trop only [n,j])
  obtain ⟨r,m,h⟩ := exists_between a
  have w := ((d.le (s (Real.log r - σ^2))).mpr (.of_le (l _))).trans (Normal.tail_exp ..)
  rw [sub_add_cancel,Real.exp_log m] at w
  exact h.not_ge w

lemma ui (ha : Sector ξ ε a) (hx : HasSt x u) :
    (t.wave a x).unitPt.UI (t.cold a).unitPt := by
  rw [← t.wave_zero ha]
  exact ⟨t.tail_ui ha hx HasSt.zero,t.tail_ui ha HasSt.zero hx⟩


lemma ready (ha : Sector ξ ε a) : (t.choir ha).Ready := by
  let b := t.choir ha
  let Y (w : Phase) := b.focus.proj (t.wave a (std w.1)).unitPt (t.ui ha (.of_std _))
  have c (w) : (Y w).Seen (t.wave a (std w.1)).unitPt := b.focus.seen_proj _
  have d (w z) : Velo.D (Y w) (Y z) = 2*(w.1-z.1)^2 :=
    ((c w).D (c z)).unique (t.chord ha (.of_std _) (.of_std _))
  have j : Y 0 = 0 := by
    have p := c 0
    rw [Prod.fst_zero,std_zero,t.wave_zero ha] at p
    exact p.unique b.tangent_zero
  have flat : Flat Y := by
    refine ⟨⟨j,fun w z u => ?_⟩,fun w q => ?_⟩
    · rw [d,d,Prod.fst_add,Prod.fst_add,add_sub_add_right_eq_sub]
    · rw [← j,d,d,show (q • w).1 = q*w.1 from rfl,Prod.fst_zero]; ring
  refine ⟨⟨Y,flat⟩,?_⟩
  intro k
  match k with
  | Baton.zero =>
    change (Y 0).Seen _
    rw [j]; exact b.tangent_zero
  | Baton.tap x l y =>
    apply (c (sts x,y)).of_tiny
    have g := t.chord ha (has_sts l) (.of_std (sts x))
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at g
    change (t.wave a x).nd (t.wave a (std (sts x))) ≺ 1
    have j := AlmostEq.trans g (AlmostEq.symm HasSt.zero)
    trop only [j]


abbrev base (ha : Sector ξ ε a) := (t.choir ha).car (t.ready ha)

lemma center (ha : Sector ξ ε a) : (t.base ha).Seen 0 (t.cold a) :=
  (t.choir ha).base_seen _

lemma runs (ha : Sector ξ ε a) (hx : HasSt x u) (v : ℝ) :
    (t.base ha).Seen (lin (u,v)) (t.wave a x) := by
  rw [← (has_sts hx.bdd).unique hx]
  exact (t.choir ha).motion _ (Baton.tap x hx.bdd v)

lemma first (ha : Sector ξ ε a) :
    (t.base ha).Seen Prod.fst (t.wave a 1) := by
  rw [show @Prod.fst ℝ ℝ = lin (1,0) from by ext; simp [lin]]
  exact t.runs ha HasSt.one 0
