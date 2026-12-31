module

public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.DG.Discrete
import OAI.NumberTheory.Langlands.DG.ShiftH

/-!
# Discrete lifting on patches
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.SubLine

open _root_.CategoryTheory DG

-- Speed up component defeq (proj/proj unification) in this file.
set_option backward.isDefEq.lazyProjDelta false
universe u

variable {ι : Type} (d : ι → ℕ) (s : Set (ι → ℚ))

/-- Underlying ordinary patch data. -/
abbrev charts (T : DGCat.{u}) :
    (Probe.cat ℚ d T).Obj ⥤ SubLine d s ⥤ T.Obj :=
  (inc d s ⋙ panel ℚ d T).flip

lemma charts_eq (T : DGCat.{u}) :
    (restrict d s T).h ⋙ lin.forget _ _ = charts d s T := by
  change ((restrict d s T).h ⋙ lin.forget _ _).flip.flip = _
  apply congrArg Functor.flip
  apply DG.KillSpec.Allows.panel_ext
  · exact lines_restrict d s
  · exact fun f x => heq_of_eq (atV_pull (inclusion d s) f x)

variable {d s} [Finite ι] [PatchAPI.{u}]
  {T : DGCat.{u}} [Stable T] {X Y : Diag (Probe.shape ℚ d) T}

/-- Negative Ext's vanish pointwise (all pairs in the patch). -/
def Clean (s : Set (ι → ℚ)) (X Y : Diag (Probe.shape ℚ d) T) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, T.NoNeg (X.ob (Probe.corner d x)) (Y.ob (Probe.corner d y))

lemma Patch.bijective (h : Patch s) (k : Clean s X Y) :
    Function.Bijective ((charts d s T).map (X := X) (Y := Y)) := by
  rw [← charts_eq]
  exact (lin.bijective ((restrict d s T).obj X) ((restrict d s T).obj Y) (fun x y => k x.level x.ok y.level y.ok)).comp
    (PatchAPI.bijective h X Y)

lemma Patch.noNeg (h : Patch s) (k : Clean s X Y) :
    (Probe.cat ℚ d T).NoNeg X Y := by
  let F := restrict d s T
  have l : (cat d s T).NoNeg (F.obj X) (F.obj Y) :=
    (lin.nonpos _).noNeg (F.obj X) (F.obj Y) (fun x y => k x.level x.ok y.level y.ok)
  intro n hn
  let z := (Probe.cat ℚ d T).shift Y n
  constructor
  intro a b
  apply (z.target X).injective
  apply (PatchAPI.bijective h _ _).injective
  exact (((z.map F).target (F.obj X)).symm.injective
    ((l n hn).allEq _ _))

lemma Patch.ext (h : Patch s) (k : Clean s X Y) {f g : X ⟶ Y}
    (eq : ∀ x ∈ s, atV f (Probe.corner d x) = atV g (Probe.corner d x)) :
    f = g := by
  apply (h.bijective k).injective
  exact NatTrans.ext (funext fun x => eq x.level x.ok)


omit [Finite ι] [PatchAPI.{u}] in
lemma edge_natural {C : Type*} [Category* C] [Preadditive C] [Linear ℚ C]
    (F G : SubLine d s ⥤ C) [F.Additive] [G.Additive] [F.Linear ℚ] [G.Linear ℚ]
    (f : ∀ x, F.obj x ⟶ G.obj x)
    (h : ∀ x y m, F.map (edge x y m) ≫ f y = f x ≫ G.map (edge x y m))
    (x y : SubLine d s) (a : x ⟶ y) : F.map a ≫ f y = f x ≫ G.map a :=
  by_edge ((Linear.rightComp ℚ _ (f y)).comp (F.mapLinearMap ℚ))
    ((Linear.leftComp ℚ _ (f x)).comp (G.mapLinearMap ℚ))
    (h x y) a

/-- Transformation built from data satisfying monomial naturality. -/
def of_edge {C : Type*} [Category* C] [Preadditive C] [Linear ℚ C]
    (F G : Line ℚ d ⥤ C) [F.Additive] [G.Additive] [F.Linear ℚ] [G.Linear ℚ]
    (f : ∀ x ∈ s, F.obj (bundle d x) ⟶ G.obj (bundle d x))
    (comm : ∀ x hx y hy (m : Monom d x y), F.map m.edge ≫ f y hy = f x hx ≫ G.map m.edge) :
    inc d s ⋙ F ⟶ inc d s ⋙ G where
  app x := f x.level x.ok
  naturality := edge_natural (inc d s ⋙ F) (inc d s ⋙ G)
    (fun x => f x.level x.ok) (fun x y m => comm x.level x.ok y.level y.ok m)

lemma Patch.exists_lift (h : Patch s) (k : Clean s X Y)
    (f : ∀ x ∈ s, (Probe.lines X).obj (bundle d x) ⟶ (Probe.lines Y).obj (bundle d x))
    (comm : ∀ x hx y hy (m : Monom d x y),
      (Probe.lines X).map m.edge ≫ f y hy = f x hx ≫ (Probe.lines Y).map m.edge) :
    ∃ g : X ⟶ Y, ∀ x hx, atV g (Probe.corner d x) = f x hx := by
  let a := of_edge (Probe.lines X) (Probe.lines Y) f comm
  obtain ⟨g,r⟩ := (h.bijective k).surjective a
  exact ⟨g, fun x hx => NatTrans.congr_app r (mk d x hx)⟩

end OAI.NumberTheory.Langlands.Probe.SubLine
