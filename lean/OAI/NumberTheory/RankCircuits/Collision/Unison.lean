/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.ClipSeen
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

@[trop_unfold] def Unison (X Y : V.Flag) := X.nd Y ≺ 1
@[trop_unfold] def Audible (X Y : V.Flag) := X.nd Y ≼ 1

lemma Unison.audible (h : Unison X Y) : Audible X Y := by trop

lemma tail_le {a : ℝˢ} {m : G.Mod a} (h : X ≤ Y.shift a m) :
    X.ntail Y 0 ≤ |G.res a| := by
  have l := Pt.tail_mono _ _ _ _ (Flag.unitPt_mono h) (le_refl Y.unitPt) (le_refl (0:G.R))
  refine l.trans ((Flag.ntail_le_nd ..).trans ?_)
  simpa using nd_translate Y m G.mod_zero

lemma tail_zero {a : ℝˢ} (m : G.Mod a) (h : X.Nudged Y a) :
    X.ntail Y (-G.res a) = 0 := by
  have p : X.shift (-a) m.neg ≤ Y.shift 0 G.mod_zero := by simpa using h.shift_le m
  have l := tail_le p
  rw [Flag.ntail_shift, zero_add, Scale.res_neg,Scale.res_zero,abs_zero] at l
  exact le_antisymm l (X.ntail_nonneg ..)

lemma audible {a} (h : X.Nudged Y a) (b : a ≼ 1 := by trop) :
    Audible X Y := by
  have m : G.Mod a := by trop
  rtrop [tail_le (h.le_shift m), tail_le (h.symm.le_shift m),
    X.ntail_nonneg Y 0,Y.ntail_nonneg X 0, X.nd_sq_eq_ntail Y]

lemma nd_add (X Y Z T : V.Flag) : (X+Z).nd (Y+T) ≤ X.nd Y + Z.nd T := by
  rw [Flag.nd, Flag.unitPt_add,Flag.unitPt_add]
  exact Pt.d_add ..

lemma nd_seg (X Z Y T : V.Flag) {p : ℝˢ} (hp : 0 ≤ p ∧ p ≤ 1) :
    (X.seg Z p).nd (Y.seg T p) ≤ X.nd Y + Z.nd T := by
  have m : G.Mod p := by trop
  rw [Flag.nd, Flag.unitPt_seg _ _ m, Flag.unitPt_seg _ _ m]
  apply (Pt.d_seg_diag _ _ _ _ (by rtrop) (by rtrop)).trans
  exact add_le_add (mul_le_of_le_one_left (Pt.d_nonneg ..) (by rtrop))
    (mul_le_of_le_one_left (Pt.d_nonneg ..) (by rtrop))

namespace Unison

lemma refl (X : V.Flag) : Unison X X := by unfold Unison; rw [Flag.nd_self]; trop

lemma symm (h : Unison X Y) : Unison Y X := by unfold Unison; rwa [Y.nd_comm]

lemma trans (h : Unison X Y) (k : Unison Y Z) : Unison X Z := by
  trop [X.nd_triangle Y Z, X.nd_nonneg Z]

lemma move (h : Unison X Y) (i : V ≃ₕ W) : Unison (i.move X) (i.move Y) := by
  unfold Unison; rwa [i.nd_move]

lemma shift (h : Unison X Y) (a : ℝˢ) (m : G.Mod a := by trop) :
    Unison (X.shift a m) (Y.shift a m) := by
  unfold Unison Flag.nd
  rw [Flag.unitPt_shift,Flag.unitPt_shift, Pt.d_shift_shift]
  exact h

lemma add (h : Unison X Y) (k : Unison Z T) : Unison (X + Z) (Y + T) := by
  trop [nd_add X Y Z T, Flag.nd_nonneg (X+Z) (Y+T)]

lemma seg (h : Unison X Y) (k : Unison Z T) {p : ℝˢ} (hp : 0 ≤ p ∧ p ≤ 1) :
    Unison (X.seg Z p) (Y.seg T p) := by
  trop [nd_seg X Z Y T hp, (X.seg Z p).nd_nonneg (Y.seg T p)]

end Unison


namespace Audible

lemma refl (X : V.Flag) : Audible X X := by unfold Audible; rw [Flag.nd_self]; trop

lemma symm (h : Audible X Y) : Audible Y X := by unfold Audible; rwa [Y.nd_comm]

lemma trans (h : Audible X Y) (k : Audible Y Z) : Audible X Z := by
  trop [X.nd_triangle Y Z, X.nd_nonneg Z]

lemma move (h : Audible X Y) (i : V ≃ₕ W) : Audible (i.move X) (i.move Y) := by
  unfold Audible; rwa [i.nd_move]

lemma shift (h : Audible X Y) (a : ℝˢ) (m : G.Mod a := by trop) :
    Audible (X.shift a m) (Y.shift a m) := by
  unfold Audible Flag.nd
  rw [Flag.unitPt_shift,Flag.unitPt_shift, Pt.d_shift_shift]
  exact h

lemma add (h : Audible X Y) (k : Audible Z T) : Audible (X + Z) (Y + T) := by
  trop [nd_add X Y Z T, Flag.nd_nonneg (X+Z) (Y+T)]

lemma seg (h : Audible X Y) (k : Audible Z T) {p : ℝˢ} (hp : 0 ≤ p ∧ p ≤ 1) :
    Audible (X.seg Z p) (Y.seg T p) := by
  trop [nd_seg X Z Y T hp, (X.seg Z p).nd_nonneg (Y.seg T p)]

end Audible

namespace Unison
variable (h : Unison X Y) (k : Unison Z T)
include h

lemma ntr : X.ntr =ₐ[2] Y.ntr := by
  trop [X.abs_ntr_sub_le_nd₁ Y,X.nd₁_le_nd Y]

include k

lemma nd : X.nd Z =ₐ[2] Y.nd T := by trop [X.abs_nd_sub_pair Y Z T]

lemma sq (a : Audible Y T) : X.nd Z ^ 2 =ₐ[2] Y.nd T ^ 2 := by trop +ring only [a,h.nd k, (X.nd Z - Y.nd T) * (X.nd Z + Y.nd T)]

lemma nowe (r) : X.nowe Z r =ₐ[2] Y.nowe T r := by
  trop [X.abs_nowe_sub Z Y T r, X.nd₁_le_nd Y, Z.nd₁_le_nd T]

lemma ntail (r) : X.ntail Z r =ₐ[2] Y.ntail T r := by trop [X.abs_ntail_sub Z Y T r]

end Unison

lemma Audible.shift_left (h : Audible X Y) (a : ℝˢ) (b : a ≼ 1) :
    Audible (X.shift a (by trop only [b])) Y := by
  have m : G.Mod a := by trop
  have l := nd_translate X m G.mod_zero
  rw [Flag.shift_zero, Scale.res_zero] at l
  apply Audible.trans _ h
  rtrop only [l,b,(X.shift a m).nd_nonneg X]

end OAI.NumberTheory.RankCircuits.Collision
