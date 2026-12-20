/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Carry

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (m : V.unitView.mass = 1)

namespace HX.Obj

include m

lemma volume_pair : (V ×ₕ V).volumeUnit = 2 * V.volumeUnit := by
  rw [mass_unitView,div_eq_one_iff_eq V.volumeUnit_pos.ne'] at m
  have t : G.res G.v⁻¹ ≤ V.volumeUnit := le_max_right ..
  rw [volumeUnit]
  rw [dim_prod,m]
  rw [max_eq_left, two_mul]
  linarith [V.volumeUnit_pos]

namespace Flag

variable (X Y X' Y' : V.Flag)

lemma npair_prod :
    (X.prod Y).npair (X'.prod Y') = (X.npair X' + Y.npair Y')/2 := by
  simp only [npair_eq,pair_prod,volume_pair m]
  ring

lemma nd_prod :
    ((X.prod Y).nd (X'.prod Y'))^2 = ((X.nd X')^2 + (Y.nd Y')^2)/2 := by
  simp only [nd_sq,d_sq_pair,pair_prod,volume_pair m]
  ring

lemma nd₁_prod :
    (X.prod Y).nd₁ (X'.prod Y') = (X.nd₁ X' + Y.nd₁ Y')/2 := by
  simp only [nd₁_eq,d₁_prod,volume_pair m]
  ring

end Flag

end HX.Obj

namespace Pas.Board.Covers

variable {S : NSA.Obj.{0}} [HIdx S] {b : Board S V} {ok}
  (h : b.Covers ok) (p : Bit S)

variable (X Y : V.Flag)

lemma send_def : h.send p X = (h.relay p).move (X.prod X) := rfl

lemma send_add : h.send p (X+Y) = h.send p X + h.send p Y := by
  simp only [send_def, ← Iso.move_add, Flag.add_prod]

lemma send_shift (a ma) : h.send p (X.shift a ma) = (h.send p X).shift a ma := by
  simp only [send_def, ← Iso.move_shift, Flag.shift_prod]

lemma send_scale (a ma) : h.send p (X.scale a ma) = (h.send p X).scale a ma := by
  simp only [send_def, ← Iso.move_scale, Flag.scale_prod]

lemma send_within {X : V.Flag} {a b} (w : X.Within a b) :
    (h.send p X).Within a b :=
  (w.prod w).move _

lemma send_box {X : V.Flag} {a} (w : X.box a) : (h.send p X).box a :=
  h.send_within p w

include m

lemma send_np : (h.send p X).npair (h.send p Y) = X.npair Y := by
  rw [send_def,send_def,Iso.npair_move,Flag.npair_prod m]; ring

open scoped HX.Sizes

lemma send_nd : (h.send p X).nd (h.send p Y) = X.nd Y := by
  rw [send_def,send_def,Iso.nd_move]
  apply (sq_eq_sq₀ (by trop) (by trop)).mp
  rw [Flag.nd_prod m]; ring

lemma send_nd₁ : (h.send p X).nd₁ (h.send p Y) = X.nd₁ Y := by
  rw [send_def,send_def,Iso.nd₁_move,Flag.nd₁_prod m]; ring
