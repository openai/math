module
public import OAI.NumberTheory.Langlands.Reservoir.Fed.AqueductSide
import OAI.NumberTheory.Langlands.Reservoir.Pike

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir
open scoped Ac

open DG _root_.CategoryTheory
variable {I : Type} {U : UFrame I} {P : I → Cloud} {w : Width}
  [Serre.Available.{0}] [Brew] [∀ i, QLinear (P i).C] [Db.Law]
  {E : DGCat.{0}} [Stable E]

namespace Fed
variable {m : Feed U P w E} {Q : Price E.triCat} {p : ℝ} {z : ℂ} (s : Fed m Q p z)

variable {E' : DGCat.{0}} [Stable E'] {d : Width} (k : d ≤ w)
  {m' : Feed U P d E'} {Q' : Price E'.triCat} {p' : ℝ} {z' : ℂ}
  (t : Fed m' Q' p' z') (θ : E' ⟶ E)

local notation "wl" => DMap.h (effWide U P k) ⋙ s.L.h
local notation "lv" => t.L.h ⋙ θ.h

lemma sent_wide : Db.Sent Q.toCuts p (wl) := by
  intro M
  let i := s.L.h.mapIso ((Db.driveUp (basinWide U P k) (Depths.Aperture.widen_exact _ k)).symm.app M)
  exact ⟨Q.high_iso (s.sent _).1 i, Q.low_iso (s.sent _).2 i⟩

variable (q : ∀ X, m.top X ⟶ θ.obj (m'.top X))
  (e : ∀ X Y f, m.valve X Y f ≫ q Y = q X ≫ θ.h.map (m'.valve X Y f))
  (c : ∀ X, Flows m Q d X (q X))

private def needle (X) :
    (lv).obj (full U P d X) ≅ (wl).obj (full U P d X) :=
  θ.h.mapIso (t.streamIso X).symm ≪≫ s.lip k (c X) ≪≫
    s.L.h.mapIso (wideFull U P w k X).symm

local notation "n" => s.needle k t θ q c

include e in
private lemma turn (X Y f) :
    CommSq ((lv).map (fullMap U P d X Y f)) (n X).hom (n Y).hom
      ((wl).map (fullMap U P d X Y f)) := by
  exact ((CommSq.mk (t.stream_nat X Y f)).vert_inv.map θ.h).vert_comp <|
    (CommSq.mk (s.lip_nat k (c X) (c Y) f _ (e X Y f))).vert_comp <|
    (CommSq.mk (wideFull_nat U P w k X Y f)).vert_inv.map s.L.h

omit [Serre.Available] [Brew] [Db.Law] in
private lemma cancel3 {C : Type*} [Category* C] {X Y Z T : C}
    (a : X ≅ Y) (b : X ≅ Z) (c : T ≅ Z) :
    a.hom ≫ (a.symm ≪≫ b ≪≫ c.symm).hom ≫ c.hom = b.hom := by simp

include e in
lemma stitch
    (coarse : ∃ l r : ℝ, ∀ X, Q'.Ioc p' (p'+1) X → Q.Ioc l r (θ.obj X)) :
    effWide U P k ≫ s.L = t.L ≫ θ ∧ ∃ v : lv ≅ wl, ∀ X,
      θ.h.map (t.streamIso X).hom ≫ v.hom.app _ ≫ s.L.h.map (wideFull U P w k X).hom =
        (s.lip k (c X)).hom := by
  obtain ⟨l, r, h⟩ := coarse
  obtain ⟨eqn, v, hv⟩ := pike (DMap.hComp _ _) (DMap.hComp t.L θ) (s.sent_wide k)
    ⟨l, r, fun M => h _ (t.sent _)⟩ (fun X => (n X).symm)
    (fun X Y f => (s.turn k t θ q e c X Y f).vert_inv.w)
  have hv' (X) : v.symm.hom.app (full U P d X) = (n X).hom :=
    congrArg Iso.inv (Iso.ext (hv X) : v.app _ = (n X).symm)
  refine ⟨eqn, v.symm, fun X => ?_⟩
  erw [hv' X]
  exact cancel3 (θ.h.mapIso _) (s.lip k (c X)) (s.L.h.mapIso _)

end Fed
end OAI.NumberTheory.Langlands.Reservoir
