/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Screen
public import OAI.NumberTheory.RankCircuits.Weave.Soft
public import OAI.NumberTheory.RankCircuits.Weave.Trailing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


open HX.Obj

/-- Capped flags, tiny d₁ apart. -/
structure Twins {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (g : Scale) (X Y : V.Flag) : Prop where
  left : X.Fits g
  right : Y.Fits g
  tiny : g.Tiny (X.d₁ Y)

namespace Twins
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {g : Scale} {X Y Z W : V.Flag}

theorem fine (h : Twins g X Y) : g.Tiny (X.finePt.d₁ Y.finePt) := by
  rw [Flag.d₁_finePt]; exact h.tiny

theorem symm (h : Twins g X Y) : Twins g Y X :=
  ⟨h.right,h.left, by rw [←Flag.d₁_finePt,Arena.Pt.d₁_comm]; exact h.fine⟩

theorem refl (x : X.Fits g) : Twins g X X :=
  ⟨x,x, by rw [←Flag.d₁_finePt,Arena.Pt.d₁_self]; rtrop⟩

theorem trans (h : Twins g X Y) (k : Twins g Y Z) : Twins g X Z :=
  ⟨h.left,k.right, by
    rw [←Flag.d₁_finePt]
    rtrop only [h.fine,k.fine,X.finePt.d₁_triangle Y.finePt Z.finePt]⟩

theorem of_cut (x : X.Fits g) (y : Y.Fits g)
    (e : ∀ t, X.cut t ≡ₐ[g] Y.cut t) : Twins g X Y :=
  ⟨x,y, Flag.SoftVia.tiny_d₁ (.of_cut x y (by intro; rw [Aperture.Screen.image_id]; exact (e _).1))
    (.of_cut y x (by intro; rw [Aperture.Screen.image_id]; exact (e _).2))⟩


theorem owe (h : Twins g X Y) (k : Twins g Z W) (a) :
    (X.owe Z a).val =ₐ[g.v] (Y.owe W a).val := by
  rtrop only [h.fine,k.fine,X.finePt.abs_owe_sub Z.finePt Y.finePt W.finePt a]

open Trailing in
theorem d_sq (h : Twins g X Y) (k : Twins g Z W) :
    (X.d Z ^ 2).val =ₐ[g.v] (Y.d W ^ 2).val :=
  (trails_d h.left k.left).aeq (trails_d h.right k.right)
    (fun t _ _ => by rtrop only [h.owe k t,k.owe h t])

end Twins
end OAI.NumberTheory.RankCircuits.Square
