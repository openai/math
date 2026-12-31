module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Bino
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service

/-! # Reading the record at an iris -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac

open CategoryTheory.Functor

-- Composite frame projections.
set_option backward.isDefEq.lazyProjDelta false

private theorem shadow
    {A C D M N : Type} [Category A] [Category C] [Category D]
    [Category M] [Category N]
    {F : A ⥤ D} {P : C ⥤ D} {g : D ⥤ N} {e : M ⥤ N}
    {k : A ⥤ M} {l : C ⥤ M}
    {X W : A} {B V : C} {Z : M} {f : X ⟶ W} {a : B ⟶ V}
    {v : F.obj W ⟶ P.obj V}
    {b : k.obj W ⟶ Z} {c : l.obj V ⟶ Z}
    (i : F ⋙ g ≅ k ⋙ e) (j : P ⋙ g ≅ l ⋙ e)
    (sq : i.hom.app W ≫ e.map b =
      g.map v ≫ j.hom.app V ≫ e.map c)
    (hf : Same (F.map f ≫ v) (P.map a)) :
    Same (e.map (k.map f ≫ b)) (e.map (l.map a ≫ c)) := by
  rw [e.map_comp,e.map_comp]
  refine ((Same.of_iso _ _ i f).symm.post (e.map b)).trans ?_
  rw [Category.assoc,sq]
  change Same (g.map (F.map f) ≫ _) _
  rw [← Category.assoc,← g.map_comp]
  refine ((hf.map _).post _).trans ?_
  rw [← Category.assoc]
  exact (Same.of_iso _ _ j a).post _

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {c z : Seal.Mode} {Y : Mint (bare x U F m).studio.heart}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

variable (k : Stereoscope t U F a m d) (v : Monocle t U F a m)
  (S : (bare x U F m).studio.Sightline F.cone c Y)
  (S' : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))
  {F₀ : (x.venue U c F m).C ⟶ (tab t U F a m z).C}
  (V : Voucher F₀)

namespace Stereoscope

variable {w : (x.scene U F m).seed.Obj} {y : ℚ} {B : (x.venue U c F m).C.Obj}
  {f : B ⟶ ((x.scene U F m).gen c).obj w}

theorem watch_here [CastLaw] [PackLaw] {n : ℕ} (b : (t.bill U F a m).Stocked n)
    {r : ℝ} (good : Y.Good r) (hy : 0 ≤ y)
    (hf : Same (F₀.h.map f ≫ V.hom.app w)
      ((pour t U F a m z).h.map (((t.scene U F a m).gen z).map (ease t U F a m w hy))))
    {i g} (eye : Iris k v S S' V i g) :
    Watches v S (k.point i) f y := by
  intro live
  have h := k.bino_at b w i live
  obtain ⟨l,val,sq⟩ := eye.square w live.white
  refine ⟨_,h.yaw,h.paid,?_⟩
  -- descend at paid sigil
  refine Same.trans ?_ (sigil_same v S' _ h.paid)
  apply (sigil_green v S' _ h.paid good).inlet.same
    (DMap.shows_one.mp (good.metal.shows_pack (U := UFrame.omega)))
  erw [← ease_sigil v S' w hy _ h.paid h.free h.zero]
  exact shadow eye.toBare eye.toPaid sq hf

theorem watch_here' [Service] [CanvasLaw] [CastLaw] [PackLaw] [IrisAPI]
    {b s} (hb : t.Backed U F a m b s) (hf : Wh t U F a m c z w y f)
    {r} (good : Y.Good r) (i) :
    Watches v S (k.point i) f y := by
  obtain ⟨hy,F₀,bill,V,h⟩ := hf
  have pr := hb.life.polished.toProduction
  obtain ⟨S'⟩ := pr.valid.sightline z (v.good good)
  obtain ⟨z,hz⟩ := Scene.tube_nonempty F.cone
  obtain ⟨u,hu,rfl⟩ := k.covers hz
  obtain ⟨_,_,e⟩ := IrisAPI.focus k v S S' V hb good bill k.cal'.pencil k.route
    ⟨u,Stencil.soft hu hz⟩
  exact k.watch_here v S S' V pr.toStocked good hy h (e i i rfl).some

end Stereoscope
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
