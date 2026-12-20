/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.Flags.Round

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth Arena

set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y Z W : V.Flag}

/-- Near in normalized distance. -/
@[trop_unfold] def Hazy (g : Scale) (X Y : V.Flag) :=
  g.Tiny (X.nd Y).val

namespace Hazy

theorem refl (X : V.Flag) : X.Hazy g X := by unfold Hazy; rw [nd_self]; rtrop only

theorem symm (h : X.Hazy g Y) : Y.Hazy g X := by unfold Hazy; rw [nd_comm]; exact h

theorem trans (a : X.Hazy g Y) (b : Y.Hazy g Z) : X.Hazy g Z := by
  rtrop [X.nd_triangle Y Z,X.nd_nonneg Z]

theorem weaken (a : X.Hazy g Y) {k} (l : k ≤ g) : X.Hazy k Y := by trop

theorem nd₁ (a : X.Hazy g Y) : g.Tiny (X.nd₁ Y).val := by
  rtrop [X.nd₁_le_nd Y,X.nd₁_nonneg Y]

theorem eq (a : X.Hazy g Y) (le : g ≤ G) : X.nd Y =ₐ[G.res g.v] 0 := by rtrop

theorem ndsq (a : X.Hazy g Y) (b : Z.Hazy g W) (x : X.Fits g) (z : Z.Fits g) (le : g ≤ G) :
    X.nd Z ^ 2 =ₐ[G.res g.v] Y.nd W ^ 2 := by
  rw [AlmostEq,sq_sub_sq]
  rtrop [abs_nd_sub_pair X Y Z W,x.nd z]

theorem round {s : Grain G} (hx : X.Within s.lo s.hi) (p : s.Pick)
    {d} (f : s.Fine d) (t : g.Tiny d) (_le : g ≤ G) :
    X.Hazy g (X.round p) := by
  have m : G.Mod d := by trop
  obtain ⟨a,b⟩ := hx.round_bounds p f m
  have x := unitPt_mono a
  have y := unitPt_mono b
  rw [unitPt_shift] at x y
  rw [Scale.res_neg] at x
  have h : X.nd (X.round p) ^ 2 ≤ G.res d ^ 2 * V.unitView.mass := by
    unfold nd
    flat X.unitPt (X.round p).unitPt using x,y
    cash
  rtrop [V.mass_unitView_le]

theorem leak (a : X.Hazy g Y) {f : V ⟶ₕ V} (v : g.Mod V.volumeUnit.val)
    (b : g.Tiny (X.leak f X).val) : g.Tiny (Y.leak f Y).val := by
  have t := a.nd₁
  rw [nd₁_eq,Flag.d₁] at t
  rtrop [V.volumeUnit_pos,Y.leak_triangle f Y X X,Y.leak_nonneg f Y]

end Hazy
end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
