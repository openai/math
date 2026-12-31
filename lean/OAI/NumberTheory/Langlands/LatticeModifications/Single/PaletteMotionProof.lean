module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Ascent
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.PaletteMotionAPI.PaletteMotion
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.FootprintColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Move palettes, preserving earlier width chambers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open Cuisine Tide Stereo Filter
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
  {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable [Db.Law] {e : Spool f U} {S : Stall f U Z}

namespace Stall

omit [GeneralizedBooleanAlgebra Z] [Db.Law]

private lemma jump_id {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    {X : ∀ i, C i} (h : ∀ᶠ i in U.f, X i = X i) :
    (ULPlan.rankedJump h).hom = aid _ := by
  change (U.ranked C).totalMap X X (fun i => ULPlan.jump (X i) (X i)) = _
  simp only [ULPlan.jump_self, ULPlan.totalMap_aid]

private lemma moves_self (S : Stall f U Z) : S.Moves S.m S.r := by
  intro _ _ _ _ _ _ _ e z
  have j : (climb e).hom = aid _ := jump_id e
  rw [j,Mor.aid_push]

end Stall

namespace Stall

variable [CoreLaw] [Pair.Illum.PanLaw]
  (c : S.PetalCache) {F F' G G' : Face}

include c

lemma between (l : Petal S.σ.left F) (r : Petal S.σ.right G)
    (l' : Petal S.σ.left F') (r' : Petal S.σ.right G') (ix : F ⊆ F') (iy : G ⊆ G')
    (adm : ((f.years I).stage U).Admits S.c F F' S.m)
    (adm' : ((f.years I).stage U).Admits S.c G G' S.m)
    (x : S.left F e) (y : S.right G e) (X : S.left F' e) (Y : S.right G' e) :
    Footprint x y X Y (S.enter F F') (S.enter G G') (S.deal x y) (S.deal X Y) :=
  let xl := l.within l' ix
  let yr := r.within r' iy
  (S.cut F' G').ascent F G S.m S.r xl yr
    (.self S.m ix xl.leaf.slots) (.self S.m iy yr.leaf.slots) adm adm'
    (c.stock l r).window (c.stock l' r').window (S.cut F G).moves_self x y X Y

end Stall

omit [Serre.Available] [Db.Law] in
lemma palette_of [CoreLaw] [Pair.Illum.PanLaw] : PaletteMotionAPI where
  footprint c _ _ l r px py _ x y x' y' :=
    Stall.between c l r (full_left c.sound) (full_right c.sound)
      l.sub r.sub px.admits py.admits x' y' x y

namespace Stall

omit [Db.Law] [GeneralizedBooleanAlgebra Z] in
private lemma pull_self [BareLaw] (S : Stall f U Z) {F}
    (h : Primed U S.p S.s F S.m) {χ : ((f.years I).venue U S.c F S.m).C.Obj → ℂ}
    (q : IsCharge (C := ((f.years I).venue U S.c F S.m).C.triCat) χ) :
    (S.enter F F).pull χ = χ := by
  have t : S.enter F F = 𝟙 _ :=
    (bareLaw f.K S.c).base.enter_id h.age
  rw [t]
  exact q.pull_id

lemma color [BareLaw] [CoreLaw] [Pair.Illum.PanLaw] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {S : Stall f U Z} (c : S.PetalCache)
    {F G} (l : Petal S.σ.left F) (r : Petal S.σ.right G)
    (px : S.Passport F S.t.fx) (py : S.Passport G S.t.fy)
    {e : Spool f U} (x : S.left S.t.fx e) (y : S.right S.t.fy e)
    (x' : S.left F e) (y' : S.right G e)
    {χ ψ} (hx : Deal.Lit S.bank x.hall χ) (hy : Deal.Lit S.bank y.hall ψ)
    (hx' : Deal.Lit S.bank x'.hall ((S.enter F S.t.fx).pull χ))
    (hy' : Deal.Lit S.bank y'.hall ((S.enter G S.t.fy).pull ψ)) (z : Z) :
    (S.deal x y).color S.bank z χ ψ =
      (S.deal x' y').color S.bank z ((S.enter F S.t.fx).pull χ) ((S.enter G S.t.fy).pull ψ) := by
  have l' := full_left c.sound
  have r' := full_right c.sound
  have fx := between c l r l' r l.sub le_rfl px.admits (Theme.Show.admits_here ..) x' y' x y'
  have fy := between c l' r l' r' le_rfl r.sub (Theme.Show.admits_here ..) py.admits x y' x y
  have ex := pull_self S c.ready.l (lit_charge hx)
  have ey := pull_self S (c.stock l r).ready.r (lit_charge hy')
  have : @IsIso DGCat _ x'.O.venue.C x.O.venue.C (S.enter F S.t.fx) := px.iso
  have : @IsIso DGCat _ y'.O.venue.C y.O.venue.C (S.enter G S.t.fy) := py.iso
  have X := fx.color_of_y c.inert (c.plays l r x' y') (c.plays l' r x y')
    hx' (ey.symm ▸ hy') hx hy' (fun i => ⟨i,rfl⟩) z
  have Y := fy.color_of_x c.inert (c.plays l' r x y') (c.plays l' r' x y)
    (ex.symm ▸ hx) hy' hx hy (fun i => ⟨i,rfl⟩) z
  erw [ey] at X
  erw [ex] at Y
  exact (X.trans Y).symm

end Stall

omit [Serre.Available] [Db.Law] in
lemma motion_of [BareLaw] [CoreLaw] [Pair.Illum.PanLaw] [ValueAPI.{1,1}] [PlotAPI.{1,1,1}] :
    MotionAPI where
  color := Stall.color

end OAI.NumberTheory.Langlands.LatticeModifications.Single
