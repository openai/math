/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Base
public import OAI.NumberTheory.RankCircuits.Assembly.NearFlag
public import OAI.NumberTheory.RankCircuits.Flags.UI


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}

open Arena

variable (X Y Z : V.Flag)

@[trop_unfold] def Jog (X Y : V.Flag) (r : ℝ) :=
  0 ≤ r ∧ X.Nudged Y (std r)

lemma unit_seg (r : ℝ) :
    (X.seg Y (std r)).unitPt = X.unitPt.seg Y.unitPt (G.ofReal r) := by
  rw [X.unitPt_seg Y (show G.Mod (std r) by trop), Scale.res_std]

lemma unit_scale (r : ℝ) :
    (X.scale (std r)).unitPt = G.ofReal r • X.unitPt := by
  rw [X.unitPt_scale, Scale.res_std]

lemma nd_triangle : X.nd Z ≤ X.nd Y + Y.nd Z := X.unitPt.d_triangle ..

lemma nd_comm : X.nd Y = Y.nd X := X.unitPt.d_comm ..

@[simp] lemma nd_self : X.nd X = 0 := X.unitPt.d_self

lemma nd_add : (X+Z).nd (Y+Z) ≤ X.nd Y := by
  rw [HX.Obj.Flag.nd_def, X.unitPt_add, Y.unitPt_add]
  exact X.unitPt.d_add_right ..

/-- One gate addition: β transport. -/
lemma lift_sq {r : ℝ} (hr : 0 ≤ r) :
    (X + Z.scale (std r)).nd Y ^ 2 - X.nd Y ^ 2 ≤
      G.ofReal r * (2*(Z.npair X - Z.npair Y) + G.ofReal r * Z.npair Z) := by
  have hn : 0 ≤ G.ofReal r := by xrtrop +cash
  have h := X.unitPt.d_add_sq Y.unitPt (G.ofReal r • Z.unitPt) 0
  simp [max_eq_left hn] at h

  simp only [HX.Obj.Flag.nd, HX.Obj.Flag.npair, HX.Obj.Flag.unitPt_add, unit_scale]
  rw [Z.unitPt.pair_self, Z.unitPt.pair_comm, Z.unitPt.pair_comm]
  linear_combination h

namespace Jog
variable {X Y Z} {r s : ℝ}

lemma nn (h : Jog X Y r) : 0 ≤ r := h.1

lemma refl (X : V.Flag) : Jog X X 0 :=
  ⟨le_rfl,.refl X⟩

lemma mono (h : Jog X Y r) (g : r ≤ s) : Jog X Y s :=
  ⟨h.nn.trans g,h.2.mono (by xrtrop +cash)⟩

lemma symm (h : Jog X Y r) : Jog Y X r := ⟨h.nn,h.2.symm⟩

lemma trans (h : Jog X Y r) (g : Jog Y Z s) : Jog X Z (r+s) :=
  ⟨add_nonneg h.nn g.nn,(h.2.trans g.2).mono (by xrtrop +cash)⟩

lemma nd (h : Jog X Y r) : X.nd Y ≤ G.ofReal r := by
  have i := h.2.nd_sq
  have j := h.2.nd₁
  rw [Scale.res_std] at i j
  cash [show 0 ≤ G.ofReal r by xrtrop +cash [h.nn]]

lemma cap (h : Jog X Y r) : Capped (X.nd Y) r := AlmostLE.of_le h.nd

lemma fits {g : Scale} (h : Jog X Y r) (y : Y.Fits g) : X.Fits g := h.2.fits y (by trop)

lemma zero_box (hr : 0 ≤ r) (h : X.box (std r)) : Jog X 0 r := by
  refine ⟨hr, ⟨?_,?_⟩⟩
  · intro u; rw [HX.Obj.Flag.cut_zero]; split
    · exact le_top
    rw [h.high (by trop)]
  · intro u; rw [HX.Obj.Flag.cut_zero]; split
    · rw [h.low (by trop)]
    · exact bot_le

lemma add {W : V.Flag} (h : Jog X Y r) (g : Jog Z W s) :
    Jog (X+Z) (Y+W) (r+s) :=
  ⟨add_nonneg h.nn g.nn,(h.2.add g.2).mono (by xrtrop +cash)⟩

lemma add_right (h : Jog X Y r) (Z : V.Flag) : Jog (X+Z) (Y+Z) r := by
  simpa only [add_zero] using h.add (refl Z)

lemma install (h : Jog X 0 r) (Y : V.Flag) : Jog (Y+X) Y r := by
  simpa using (refl Y).add h

lemma scale (h : Jog X Y r) (hs : 0 ≤ s) :
    Jog (X.scale (std s)) (Y.scale (std s)) (s*r) :=
  ⟨mul_nonneg hs h.nn,(h.2.scale (std s)).mono (by xrtrop +cash)⟩

lemma scale₀ (h : Jog X 0 r) (hs : 0 ≤ s) :
    Jog (X.scale (std s)) 0 (s*r) := by
  have := h.scale hs
  simpa using this

lemma norm (h : Jog X 0 r) : X.nnorm ≤ G.ofReal r := by
  rw [← X.nd_zero]; exact h.nd

lemma diag (h : Jog X 0 r) : X.npair X ≤ G.ofReal r ^ 2 := by
  rw [HX.Obj.Flag.npair, X.unitPt.pair_self]
  cash [h.norm]

lemma drift (h : Jog X 0 r) (g : Capped (Y.nd Z) s) :
    Capped (X.npair Y - X.npair Z) (r*s) := by
  have u := le_trans (le_abs_self _) (Y.unitPt.abs_pair_sub Z.unitPt X.unitPt)
  refine (g.scale h.nn).down (AlmostLE.of_le ?_)
  rw [HX.Obj.Flag.npair,HX.Obj.Flag.npair,X.unitPt.pair_comm,X.unitPt.pair_comm,mul_comm]
  exact u.trans (mul_le_mul_of_nonneg_left h.norm (Y.unitPt.d_nonneg _))

lemma zero_ui (h : Jog X 0 r) : X.unitPt.UI 0 := by
  rw [← HX.Obj.Flag.unitPt_zero]
  have bound {A B : V.Flag} (h : Jog A B r) : A.unitPt.UITail B.unitPt := by
    apply Pt.UITail.of_shift (b := G.res (-(std r))) _ (by rtrop)
    rw [← A.unitPt_shift (show G.Mod (-(std r)) by trop)]
    exact HX.Obj.Flag.unitPt_mono (h.2.shift_le)
  exact ⟨bound h, bound h.symm⟩

lemma half (h : Jog X Z r) (g : Jog Y Z r) :
    Jog (X.seg Y (std (1/2:ℝ))) Z r := by
  have l := h.2.seg g.2 (t:=std (1/2:ℝ)) (by xrtrop +cash) (by xrtrop +cash)
  rw [HX.Obj.Flag.seg_self] at l
  exact ⟨h.nn, l.mono (by cash)⟩

lemma move (h : Jog X Y r) (u : V.Aut) :
    Jog (u.move X) (u.move Y) r := ⟨h.nn, h.2.move _⟩

end Jog

@[trop_unfold] def Span (X Y : V.Flag) (r : ℝ) := Capped (X.nd Y) r

lemma Jog.span {X Y : V.Flag} {r} (h : Jog X Y r) : Span X Y r := h.cap

namespace Span

variable {X Y Z} {r s : ℝ}

lemma cap (h : Span X Y r) : Capped (X.nd Y) r := h

lemma nn (h : Span X Y r) : 0 ≤ r :=
  (h.cap.down (AlmostLE.of_le (X.unitPt.d_nonneg _))).nonneg

lemma of_tiny (h : X.nd Y ≺ 1) : Span X Y 0 :=
  Capped.zero.down (by trop only [h])

lemma refl (X : V.Flag) : Span X X 0 := (Jog.refl X).span

lemma mono (h : Span X Y r) (k : r ≤ s) : Span X Y s := h.cap.mono k

lemma symm (h : Span X Y r) : Span Y X r := by rw [Span,nd_comm]; exact h

lemma trans (h : Span X Y r) (g : Span Y Z s) : Span X Z (r+s) :=
  (h.cap.add g.cap).down (AlmostLE.of_le (nd_triangle ..))

lemma mul {W : V.Flag} (h : Span X Y r) (g : Span Z W s) :
    Capped (X.nd Y * Z.nd W) (r*s) := by
  refine (g.cap.scale h.nn).down ?_
  xtrop only [h,g]

/-- Transport horizontal budget gain back from a nearby reference. -/
lemma square {W : V.Flag} (h : Span X Y r) (g : Span Z W s) :
    Capped ((X.nd W ^ 2 - X.nd Z ^ 2) - (Y.nd W ^ 2 - Y.nd Z ^ 2)) (2*(r*s)) := by
  refine ((h.mul g).scale (by norm_num)).down ?_
  rw [EmbedStd.ofNat, ← mul_assoc]
  trop only [X.unitPt.d_quad Y.unitPt Z.unitPt W.unitPt]

end Span
