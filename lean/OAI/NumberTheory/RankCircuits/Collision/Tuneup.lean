/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Ducking

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

lemma stack (X : V.Flag) {a b : ℝˢ} (p : 0 ≤ a) (q : 0 ≤ b)
    (m : G.Mod a) (n : G.Mod b) :
    (X.scale a m).scale b n = X.scale (b*a) (n.mul m) := by
  rcases p.eq_or_lt with rfl|p
  · simp
  rcases q.eq_or_lt with rfl|q
  · simp
  ext1
  rw [Flag.cut_scale q,Flag.cut_scale p, Flag.cut_scale (mul_pos q p),
    div_mul_eq_div_div]

lemma move_ntail (u : V.Aut) (X Y : V.Flag) (a) :
    (u.move X).ntail (u.move Y) a = X.ntail Y a := by
  -- tail via nd(sup,Y)
  rw [Flag.ntail,Flag.ntail,Pt.tail_eq,Pt.tail_eq]
  rw [← Scale.res_val a, ← Flag.unitPt_shift _ a.mod, ← Flag.unitPt_shift _ a.mod,
      ← Flag.unitPt_sup, ← Flag.unitPt_sup]
  rw [← u.move_shift,← u.move_sup]
  exact u.nd_move _ _

@[trop_unfold] def Zoom (G : Scale) (ε : ℝˢ) :=
  0 < ε ∧ G.Mod ε ∧ G.Mod ε⁻¹

namespace Zoom

variable {ε : ℝˢ} (z : Zoom G ε)
include z

lemma ipos : 0 < ε⁻¹ := inv_pos.mpr z.1
lemma pos : 0 < G.res ε := by rtrop

/-- Leave the given transform and normalize. -/
def up (u : V.Aut) (X : V.Flag) := u.symm.move (X.scale ε⁻¹ z.2.2)

lemma up_add (u : V.Aut) (X Y) :
    z.up u (X + Y) = z.up u X + z.up u Y := by
  rw [up, Flag.scale_add,Iso.move_add]; rfl


variable (u : V.Aut)

lemma up_scale (X) {a} (m : G.Mod a) :
    z.up u (X.scale a m) = (z.up u X).scale a m := by
  rcases le_total 0 a with p|p
  · simp only [up,← Iso.move_scale,stack _ p z.ipos.le, stack _ z.ipos.le p,
      mul_comm ε⁻¹ a]
  simp [up,Flag.scale_of_nonpos p]

lemma up_seg (X Y t) :
    z.up u (X.seg Y t) = (z.up u X).seg (z.up u Y) t := by
  rw [Flag.seg,z.up_add,z.up_scale,z.up_scale]; rfl

lemma arrive (X : V.Flag) :
    z.up u ((u.move X).scale ε z.2.1) = X := by
  simp only [up, stack _ z.1.le z.ipos.le,
    inv_mul_cancel₀ z.1.ne', Flag.scale_one, Iso.symm_move_move]

lemma up_shift (X) {d} (m : G.Mod d) :
    z.up u (X.shift (ε*d) (z.2.1.mul m)) = (z.up u X).shift d m := by
  simp only [up,bend_shift _ z.ipos.le, Iso.move_shift,
    inv_mul_cancel_left₀ z.1.ne']

lemma inv : G.res ε⁻¹ = (G.res ε)⁻¹ := Scale.res_inv z.2.1 (by trop)

lemma up_nd (X Y) :
    (z.up u X).nd (z.up u Y) = X.nd Y / G.res ε := by
  rw [up,up,Iso.nd_move,Flag.nd,Flag.unitPt_scale,Flag.unitPt_scale,
      z.inv,Pt.d_smul,max_eq_left (inv_pos.mpr z.pos).le,div_eq_inv_mul]

lemma up_ntr (X) :
    (z.up u X).ntr = X.ntr / G.res ε := by
  rw [up,Iso.ntr_move,Flag.ntr,Flag.unitPt_scale,z.inv,Pt.tr_smul,
      max_eq_left (inv_pos.mpr z.pos).le,div_eq_inv_mul]

lemma up_nowe (X Y) :
    (z.up u X).nowe (z.up u Y) 0 = X.nowe Y 0 / G.res ε := by
  rw [up,up,Iso.nowe_move,Flag.nowe,Flag.unitPt_scale,Flag.unitPt_scale,z.inv,div_eq_inv_mul]
  simpa using Pt.owe_smul X.unitPt Y.unitPt 0 (inv_pos.mpr z.pos).le

lemma up_ntail (X Y) (a) :
    (z.up u X).ntail (z.up u Y) a = X.ntail Y (G.res ε*a) / G.res ε := by
  rw [up,up,move_ntail,Flag.ntail,Flag.unitPt_scale,Flag.unitPt_scale,z.inv,div_eq_inv_mul]
  simpa only [inv_mul_cancel_left₀ z.pos.ne'] using
    Pt.tail_smul X.unitPt Y.unitPt (G.res ε*a) (inv_pos.mpr z.pos).le

/-- Playback of a normalized flag by a transformed raw flag. -/
def Plays (u : V.Aut) (raw norm : V.Flag) := Unison (z.up u raw) norm

namespace Plays

variable {z u} {X' Y' : V.Flag} (x : z.Plays u X X')
include x

lemma approx (p : Unison X' Y') : z.Plays u X Y' := Unison.trans x p

lemma tr : X.ntr / G.res ε =ₐ[2] X'.ntr := by rw [← z.up_ntr u]; exact Unison.ntr x

lemma shift (d) (m : G.Mod d) :
    z.Plays u (X.shift (ε*d) (z.2.1.mul m)) (X'.shift d m) := by
  rw [Plays,z.up_shift u _ m]
  exact Unison.shift x _ m

variable (y : z.Plays u Y Y')
include y

lemma nd : X.nd Y / G.res ε =ₐ[2] X'.nd Y' := by rw [← z.up_nd u]; exact Unison.nd x y

lemma sq (a : Audible X' Y') :
    (X.nd Y / G.res ε) ^ 2 =ₐ[2] (X'.nd Y') ^ 2 := by rw [← z.up_nd u]; exact Unison.sq x y a

lemma nowe : X.nowe Y 0 / G.res ε =ₐ[2] X'.nowe Y' 0 := by
  rw [← z.up_nowe u]; exact Unison.nowe x y 0

lemma ntail (r) : X.ntail Y (G.res ε*r) / G.res ε =ₐ[2] X'.ntail Y' r := by
  rw [← z.up_ntail u]; exact Unison.ntail x y r

lemma add : z.Plays u (X+Y) (X'+Y') := by rw [Plays,z.up_add]; exact Unison.add x y

lemma seg {t} (p : 0 ≤ t ∧ t ≤ 1) :
    z.Plays u (X.seg Y t) (X'.seg Y' t) := by rw [Plays,z.up_seg]; exact Unison.seg x y p

end Plays

lemma plays_iff (X Y) :
    z.Plays u X Y ↔ Unison (X.scale ε⁻¹ z.2.2) (u.move Y) :=
  ⟨fun h => by simpa [up] using Unison.move h u,
   fun h => by simpa [Plays,up] using Unison.move h u.symm⟩

end Zoom
end OAI.NumberTheory.RankCircuits.Collision
