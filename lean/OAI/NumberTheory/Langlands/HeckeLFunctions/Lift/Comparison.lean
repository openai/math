module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.LiftExtension

/-!
# Comparing lift extensions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open FundamentalCurve.Sites CategoryTheory

variable {k : Type} [CommRing k] {X X' X'' : Display k}

/-- A morphism of coefficient presheaves over a map of sites. -/
@[ext]
structure VMor (F : DisplayMap X' X) (T : VP X) (T' : VP X') where
  app (Y) : VAt T (F.obj Y) →ₗ[ℝ] VAt T' Y
  natural ⦃Z Y⦄ (f : Z ⟶ Y) (x) : resm T' f (app Y x) = app Z (resm T (F.map f) x)

variable {F : DisplayMap X' X} {G : DisplayMap X'' X'} {F' : DisplayMap X' X}

namespace VMor

variable {T : VP X} {T' : VP X'} {T'' : VP X''}

/-- As a natural transformation. -/
def hom (m : VMor F T T') : F.functor.op ⋙ T ⟶ T' :=
  mkAppm m.app m.natural

/-- Identity. -/
def id (T : VP X) : VMor (.id X) T T where
  app _ := LinearMap.id
  natural _ _ _ _ := rfl

/-- Composite in diagrammatic order. -/
def comp (m : VMor F T T') (n : VMor G T' T'') : VMor (G.comp F) T T'' where
  app Y := (n.app Y).comp (m.app (G.obj Y))
  natural _ _ f x := (n.natural _ _).trans (congrArg _ (m.natural (G.map f) x))

set_option backward.isDefEq.respectTransparency.types false in
/-- Postchange the site map by a transformation. -/
def along (m : VMor F T T') (e : F.functor ⟶ F'.functor) : VMor F' T T' where
  app Y := (m.app Y).comp (resm T (e.app Y))
  natural Z Y f x := by
    have h : F.map f ≫ e.app Y = e.app Z ≫ F'.map f := e.naturality f
    simp only [LinearMap.comp_apply, m.natural, ← resm_comp_apply]
    exact congrArg (fun t => m.app Z (resm T t x)) h

@[simp] theorem id_app (T : VP X) (Y : X.Test) (x : VAt T Y) :
    (id T).app Y x = x := rfl

@[simp] theorem comp_app (m : VMor F T T') (n : VMor G T' T'') (Y) (x) :
    (m.comp n).app Y x = n.app Y (m.app (G.obj Y) x) := rfl

@[simp] theorem along_app (m : VMor F T T') (e : F.functor ⟶ F'.functor) (Y) (x) :
    (m.along e).app Y x = m.app Y (resm T (e.app Y) x) := rfl


/-- Restrict to subpresheaves. -/
def sub (m : VMor F T T') (S : VSub T) (S' : VSub T')
    (h : ∀ Y x, x ∈ S.on (F.obj Y) → m.app Y x ∈ S'.on Y) :
    VMor F S.pre S'.pre where
  app Y := (m.app Y).restrict (h Y)
  natural _ _ f x := Subtype.ext (m.natural f x.val)

/-- Product comparison. -/
def prodMap {D : VP X} {D' : VP X'} (m : VMor F T T') (n : VMor F D D') :
    VMor F (vpProd T D) (vpProd T' D') where
  app Y := (m.app Y).prodMap (n.app Y)
  natural _ _ f x := Prod.ext (m.natural f x.1) (n.natural f x.2)

end VMor

namespace Extension

variable {P P' P'' : Type} [AddCommGroup P] [Module ℝ P]
    [AddCommGroup P'] [Module ℝ P'] [AddCommGroup P''] [Module ℝ P'']

/-- Comparison of extensions over a display map. -/
@[ext]
structure Comparison (E : Extension X P) (E' : Extension X' P') (F : DisplayMap X' X) where
  t : VMor F E.T E'.T
  d : VMor F E.D E'.D
  p : P →ₗ[ℝ] P'
  lifted ⦃Y x a y⦄ : E.Lifted x a y → E'.Lifted (t.app Y x) (p a) (d.app Y y)
  lifts ⦃Y x a⦄ : E.Lifts x a → E'.Lifts (t.app Y x) (p a)

variable {E : Extension X P} {E' : Extension X' P'} {E'' : Extension X'' P''}

namespace Comparison

/-- Identity. -/
def id (E : Extension X P) : Comparison E E (.id X) where
  t := .id _
  d := .id _
  p := .id
  lifted _ _ _ _ h := h
  lifts _ _ _ h := h

/-- Composite in diagrammatic order. -/
def comp (m : Comparison E E' F) (n : Comparison E' E'' G) :
    Comparison E E'' (G.comp F) where
  t := m.t.comp n.t
  d := m.d.comp n.d
  p := n.p.comp m.p
  lifted _ _ _ _ h := n.lifted (m.lifted h)
  lifts _ _ _ h := n.lifts (m.lifts h)

variable (m : Comparison E E' F)

/-- Change the site map by a transformation. -/
def along (e : F.functor ⟶ F'.functor) : Comparison E E' F' where
  t := m.t.along e
  d := m.d.along e
  p := m.p
  lifted Y _ _ _ h := m.lifted (h.res (e.app Y))
  lifts Y _ _ h := m.lifts (h.res (e.app Y))

/-- Comparison of labels. -/
def label : VMor F E.Label E'.Label where
  app Y := (m.t.app Y).prodMap m.p
  natural _ _ f x := Prod.ext (m.t.natural f x.1) rfl

/-- Comparison of coefficients. -/
def onA : VMor F E.A E'.A :=
  m.d.sub E.asub E'.asub fun Y _ hx => by
    have h := m.lifted (Y := Y) (E.mem_asub.mp hx)
    rw [map_zero, map_zero] at h
    exact E'.mem_asub.mpr h

/-- Comparison on liftable labels. -/
def onB : VMor F E.B E'.B :=
  m.label.sub E.bsub E'.bsub fun Y _ hx =>
    E'.mem_bsub.mpr (m.lifts (Y := Y) (E.mem_bsub.mp hx))

/-- Comparison of lifts. -/
def onC : VMor F E.C E'.C :=
  (m.label.prodMap m.d).sub E.csub E'.csub fun Y _ hx =>
    E'.mem_csub.mpr (m.lifted (Y := Y) (E.mem_csub.mp hx))

/-- Comparison of zero-profile lifts. -/
def onC₀ : VMor F E.C₀ E'.C₀ :=
  (m.t.prodMap m.d).sub E.c₀sub E'.c₀sub fun Y _ hx => by
    have h := m.lifted (Y := Y) (E.mem_c₀sub.mp hx)
    rw [map_zero] at h
    exact E'.mem_c₀sub.mpr h

@[simp] theorem label_app (Y) (x) :
    m.label.app Y x = (m.t.app Y x.1, m.p x.2) := rfl

@[simp] theorem onA_val (Y) (x) :
    (m.onA.app Y x).val = m.d.app Y x.val := rfl

@[simp] theorem onB_val (Y) (x) :
    (m.onB.app Y x).val = m.label.app Y x.val := rfl

@[simp] theorem onC_val (Y) (x) :
    (m.onC.app Y x).val = (m.label.app Y x.val.1, m.d.app Y x.val.2) := rfl

@[simp] theorem onC₀_val (Y) (x) :
    (m.onC₀.app Y x).val = (m.t.app Y x.val.1, m.d.app Y x.val.2) := rfl

end Comparison
end Extension
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
