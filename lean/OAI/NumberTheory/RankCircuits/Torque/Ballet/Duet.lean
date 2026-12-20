/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Flags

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

namespace Wide

variable (hv : Wide V)
include hv
variable (X Y X' Y' : V.Flag)

lemma ntr : (X.prod Y).ntr = (X.ntr + Y.ntr)/2 := by
  simp only [HX.Obj.Flag.ntr_eq, HX.Obj.Flag.tr_prod, hv.double, ← add_div]
  ring

lemma npair :
    (X.prod Y).npair (X'.prod Y') = (X.npair X' + Y.npair Y')/2 := by
  simp only [HX.Obj.Flag.npair_eq, HX.Obj.Flag.pair_prod, hv.double, ← add_div]
  ring

lemma nd_sq : (X.prod Y).nd (X'.prod Y') ^ 2 = (X.nd X' ^ 2 + Y.nd Y' ^ 2)/2 := by
  simp only [HX.Obj.Flag.nd_sq, HX.Obj.Flag.d_sq_pair, HX.Obj.Flag.pair_prod, hv.double, ← add_div]
  ring

lemma ntail_sq (a) :
    (X.prod Y).ntail (X'.prod Y') a ^ 2 =
      (X.ntail X' a ^ 2 + Y.ntail Y' a ^ 2)/2 := by
  simp only [HX.Obj.Flag.ntail_sq, HX.Obj.Flag.tail_eq_val, HX.Obj.Flag.shift_prod,
    HX.Obj.Flag.sup_prod, ← HX.Obj.Flag.nd_sq]
  exact hv.nd_sq ..

lemma seat_bound (Z : (V ×ₕ V).Flag) :
    (Z.left.nd X ^ 2 + Z.right.nd Y ^ 2)/2 ≤ Z.nd (X.prod Y) ^ 2 := by
  rw [← hv.nd_sq, HX.Obj.Flag.nd_sq, HX.Obj.Flag.nd_sq]
  refine div_le_div_of_nonneg_right ?_ (HX.Obj.volumeUnit_pos _).le
  simp only [HX.Obj.Flag.d_sq_pair, HX.Obj.Flag.pair_prod,
    HX.Obj.Flag.pair_self_left_right]
  have h := Z.pair_left_right (X.prod Y)
  rw [HX.Obj.Flag.left_prod, HX.Obj.Flag.right_prod] at h
  linear_combination 2*h

lemma span {X Y X' Y' : V.Flag} {r : ℝ} (x : Span X X' r) (y : Span Y Y' r) :
    Span (X.prod Y) (X'.prod Y') r := by
  xtrop only [hv.nd_sq X Y X' Y',x,y]

end Wide

lemma Jog.prod {X Y X' Y' : V.Flag} {r : ℝ} (x : Jog X X' r) (y : Jog Y Y' r) :
    Jog (X.prod Y) (X'.prod Y') r :=
  ⟨x.nn, ⟨fun u => HX.Obj.Flag.Duo.mono (x.2.cut u) (y.2.cut u),
    fun u => HX.Obj.Flag.Duo.mono (x.2.back u) (y.2.back u)⟩⟩

section
variable (M : V.Aut) (X Y : V.Flag)

lemma move_pair : (M.move X).npair (M.move Y) = X.npair Y :=
  by rw [HX.Obj.Flag.npair_eq,M.pair_move,X.npair_eq]

lemma move_nd : (M.move X).nd (M.move Y) = X.nd Y := by
  apply (sq_eq_sq₀ (Pt.d_nonneg ..) (Pt.d_nonneg ..)).mp
  simp only [HX.Obj.Flag.nd_sq, HX.Obj.Flag.d_sq_pair, M.pair_move]

lemma move_ntr : (M.move X).ntr = X.ntr := by simp [HX.Obj.Flag.ntr_eq]

lemma move_ntail_sq (u) : (M.move X).ntail (M.move Y) u ^ 2 = X.ntail Y u ^ 2 := by
  rw [HX.Obj.Flag.ntail_sq,HX.Obj.Flag.ntail_sq,HX.Obj.Flag.tail_eq_val,
    ← M.move_shift, ← M.move_sup, ← HX.Obj.Flag.nd_sq,move_nd,
    HX.Obj.Flag.tail_eq_val,HX.Obj.Flag.nd_sq]

lemma Span.move {X Y : V.Flag} {r} (x : Span X Y r) : Span (M.move X) (M.move Y) r := by
  rw [Span,move_nd]
  exact x

end

namespace Play

variable (p : Play d q ε V) (j : ℕ) (F G' : Bin → V.Flag)

/-- A marked pair. -/
def duet : (V ×ₕ V).Flag :=
  couple fun i => (p.M (reg j i)).move (F i)

lemma duet_change {F G' : Bin → V.Flag} (h : ∀ i, F i = G' i) :
    p.duet j F = p.duet j G' := by rw [funext h]

lemma duet_zero : p.duet j (fun _ => 0) = 0 := by simp [duet,couple]

lemma duet_add : p.duet j F + p.duet j G' = p.duet j (fun i => F i + G' i) :=
  by simp [duet,couple,HX.Obj.Flag.add_prod]

lemma duet_scale (r : ℝ) :
    (p.duet j F).scale (std r) = p.duet j (fun i => (F i).scale (std r)) :=
  by simp [duet,couple,HX.Obj.Flag.scale_prod]

lemma duet_inf : p.duet j F ⊓ p.duet j G' = p.duet j (fun i => F i ⊓ G' i) :=
  by simp [duet,couple,HX.Obj.Flag.inf_prod]
lemma duet_sup : p.duet j F ⊔ p.duet j G' = p.duet j (fun i => F i ⊔ G' i) :=
  by simp [duet,couple,HX.Obj.Flag.sup_prod]
lemma duet_seg (r) :
    (p.duet j F).seg (p.duet j G') r = p.duet j (fun i => (F i).seg (G' i) r) :=
  by simp [duet,couple,HX.Obj.Flag.seg_prod]

lemma duet_pair (hv : Wide V) : (p.duet j F).npair (p.duet j G') =
    ((F .main).npair (G' .main) + (F .store).npair (G' .store))/2 :=
  by rw [duet,duet,couple,couple,hv.npair,move_pair,move_pair]

lemma duet_ntr (hv : Wide V) : (p.duet j F).ntr =
    ((F .main).ntr + (F .store).ntr)/2 :=
  by rw [duet,couple,hv.ntr,move_ntr,move_ntr]

lemma duet_nd_sq (hv : Wide V) : (p.duet j F).nd (p.duet j G') ^ 2 =
    ((F .main).nd (G' .main)^2 + (F .store).nd (G' .store)^2)/2 :=
  by rw [duet,duet,couple,couple,hv.nd_sq,move_nd,move_nd]

variable {F G'}

lemma duet_span (hv : Wide V) {r} (h : ∀ i, Span (F i) (G' i) r) :
    Span (p.duet j F) (p.duet j G') r :=
  hv.span ((h _).move _) ((h _).move _)

lemma duet_jog {r} (h : ∀ i, Jog (F i) (G' i) r) :
    Jog (p.duet j F) (p.duet j G') r := ((h _).move _).prod ((h _).move _)

lemma duet_jog₀ {r} (h : ∀ i, Jog (F i) 0 r) :
    Jog (p.duet j F) 0 r := p.duet_zero j ▸ p.duet_jog j h

lemma duet_uitail (hv : Wide V) (h : ∀ i, (F i).unitPt.UITail (G' i).unitPt) :
    (p.duet j F).unitPt.UITail (p.duet j G').unitPt := by
  intro u lo hu
  have s : (p.duet j F).ntail (p.duet j G') (-u) ^ 2 =
      ((F .main).ntail (G' .main) (-u)^2 + (F .store).ntail (G' .store) (-u)^2)/2 :=
    by rw [duet,duet,couple,couple,hv.ntail_sq,move_ntail_sq,move_ntail_sq]
  trop only [s,h .main lo hu,h .store lo hu]

lemma duet_ui (hv : Wide V) (h : ∀ i, (F i).unitPt.UI (G' i).unitPt) :
    (p.duet j F).unitPt.UI (p.duet j G').unitPt :=
  ⟨p.duet_uitail j hv (fun i => (h i).pos), p.duet_uitail j hv (fun i => (h i).neg)⟩

end Play
