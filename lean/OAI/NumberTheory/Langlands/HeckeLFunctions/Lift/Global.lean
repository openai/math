module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Global

/-!
# Lift extension with global labels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open FundamentalCurve.Sites CategoryTheory

variable {k : Type} [CommRing k] {X X' : Display k} {F : DisplayMap X' X}
variable {T : VP X} {T' : VP X'}

/-- Map on global sections. -/
def VMor.sections (m : VMor F T T') : Γₘ T →ₗ[ℝ] Γₘ T' :=
  (Γₘ.map m.hom).comp (Γₘ.res F.functor)

@[simp] theorem VMor.sections_app (m : VMor F T T') (x : Γₘ T) (Y) :
    (m.sections x).app Y = m.app Y (x.app (F.obj Y)) := rfl

namespace Extension

variable {P P' : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
    (E : Extension X P) {E' : Extension X' P'} {Y : X.Test}

/-- Global labels with constant profile. -/
abbrev GL := Γₘ E.T × P

/-- A global label has lifts locally. -/
def Has (x : E.GL) : Prop :=
  ∀ Y, E.Lifts (x.1.app Y) x.2

/-- Lift of a global label. -/
def Global (x : E.GL) (d : Γₘ E.D) : Prop :=
  ∀ Y, E.Lifted (x.1.app Y) x.2 (d.app Y)

variable {E}

theorem Global.has {x d} (h : E.Global x d) : E.Has x :=
  fun Y => (h Y).lifts


theorem Global.zero (E : Extension X P) : E.Global 0 0 :=
  fun Y => Lifted.zero _ Y

theorem Global.add {x d x' d'} (h : E.Global x d) (h' : E.Global x' d') :
    E.Global (x+x') (d+d') :=
  fun Y => (h Y).add (h' Y)

theorem Global.smul {x d} (c : ℝ) (h : E.Global x d) :
    E.Global (c • x) (c • d) :=
  fun Y => (h Y).smul c

/-- Labels globally locally liftable. -/
def valid (E : Extension X P) : Submodule ℝ E.GL where
  carrier := {x | E.Has x}
  zero_mem' := (Global.zero E).has
  add_mem' h h' Y := (h Y).add (h' Y)
  smul_mem' c _ h Y := (h Y).smul c

namespace Comparison

variable (m : Comparison E E' F)

/-- Comparison of global labels. -/
def gl : E.GL →ₗ[ℝ] E'.GL :=
  m.t.sections.prodMap m.p

theorem has {x} (h : E.Has x) : E'.Has (m.gl x) :=
  fun Y => m.lifts (Y := Y) (h _)

theorem global_lift {x d} (h : E.Global x d) :
    E'.Global (m.gl x) (m.d.sections d) :=
  fun Y => m.lifted (Y := Y) (h _)

end Comparison

variable {W W' : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup W'] [Module ℝ W']


variable (E) (s : W →ₗ[ℝ] E.GL)

/-- Linear map for a family of locally liftable labels into global sections. -/
def sectionsB (h : ∀ w, E.Has (s w)) : W →ₗ[ℝ] Γₘ E.B where
  toFun w := .mk (fun Y => ⟨((s w).1.app Y, (s w).2), E.mem_bsub.mpr (h w Y)⟩)
    fun f => Subtype.ext (Prod.ext ((s w).1.natural f) rfl)
  map_add' v w := by
    apply Γₘ.ext; intro Y; apply Subtype.ext
    change ((s (v+w)).1.app Y, (s (v+w)).2) = _
    rw [map_add]
    rfl
  map_smul' c w := by
    apply Γₘ.ext; intro Y; apply Subtype.ext
    change ((s (c • w)).1.app Y, (s (c • w)).2) = _
    rw [map_smul]
    rfl

/-- Replace labels by a constant parameter space W. -/
def lsub : VSub (vpProd (vpConst X W) E.D) where
  on Y :=
    { carrier := {x | E.Lifted ((s x.1).1.app Y) (s x.1).2 x.2}
      zero_mem' := by
        change E.Lifted ((s 0).1.app Y) (s 0).2 0
        rw [map_zero]; exact .zero ..
      add_mem' := fun {x y} hx hy => by
        change E.Lifted ((s (x.1+y.1)).1.app Y) (s (x.1+y.1)).2 _
        rw [map_add]; exact Lifted.add hx hy
      smul_mem' := fun c x h => by
        change E.Lifted ((s (c • x.1)).1.app Y) (s (c • x.1)).2 _
        rw [map_smul]; exact Lifted.smul c h }
  res _ Y f x h := by
    change E.Lifted ((s x.1).1.app Y) (s x.1).2 _
    rw [← (s x.1).1.natural f]
    exact Lifted.res h f

/-- Lift extension with constant parameter. -/
abbrev L := (E.lsub s).pre


theorem mem_lsub {x} :
    x ∈ (E.lsub s).on Y ↔ E.Lifted ((s x.1).1.app Y) (s x.1).2 x.2 := Iff.rfl

theorem lsub_local : (E.lsub s).IsLocal := by
  intro Y x h
  apply (E.mem_lsub s).mpr
  exact Lifted.locality (h.mono fun _ f hf => by
    have hn : resm E.T f ((s x.1).1.app Y) = _ := (s x.1).1.natural f
    rw [hn]
    exact (E.mem_lsub s).mp hf)

/-- Inclusion. -/
def iL : E.A ⟶ E.L s :=
  mkAppm (fun Y => {
    toFun x := ⟨(0,x.val), (E.mem_lsub s).mpr (by
      change E.Lifted ((s 0).1.app Y) (s 0).2 x.val
      rw [map_zero]
      exact E.mem_asub.mp x.property)⟩
    map_add' _ _ := Subtype.ext (Prod.ext (add_zero _).symm rfl)
    map_smul' _ _ := Subtype.ext (Prod.ext (smul_zero _).symm rfl)
  }) fun _ _ _ _ => rfl

/-- Label. -/
def tag (Y) : VAt (E.L s) Y →ₗ[ℝ] W where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem iL_val (x : VAt E.A Y) :
    (appm (E.iL s) Y x).val = (0,x.val) := rfl

theorem iL_injective (Y) : Function.Injective (appm (E.iL s) Y) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : VAt (E.L s) Y => x.val.2) h)

theorem iL_tag_exact (x : VAt (E.L s) Y) :
    E.tag s Y x = 0 ↔ x ∈ Set.range (appm (E.iL s) Y) := by
  constructor
  · intro hx
    change x.val.1 = 0 at hx
    have h := (E.mem_lsub s).mp x.property
    rw [hx, map_zero] at h
    exact ⟨⟨_, E.mem_asub.mpr h⟩, Subtype.ext (Prod.ext hx.symm rfl)⟩
  · rintro ⟨_, rfl⟩; rfl

theorem tag_surjective (w) (h : E.Has (s w)) (Y) :
    Locally Y fun Z _ => w ∈ Set.range (E.tag s Z) := by
  refine Locally.mono (h Y) fun Z f ⟨d, hd⟩ => ?_
  have hn : resm E.T f ((s w).1.app Y) = _ := (s w).1.natural f
  rw [hn] at hd
  exact ⟨⟨(w,d), (E.mem_lsub s).mpr hd⟩, rfl⟩

variable {E}

/-- Comparison on extensions with constant label parameter. -/
def Comparison.onL (m : Comparison E E' F)
    (s' : W' →ₗ[ℝ] E'.GL) (g : W →ₗ[ℝ] W') (h : ∀ w, s' (g w) = m.gl (s w)) :
    VMor F (E.L s) (E'.L s') where
  app Y := (g.prodMap (m.d.app Y)).restrict fun x hx => by
    apply (E'.mem_lsub s').mpr
    rw [show (g.prodMap (m.d.app Y)) x = (g x.1, m.d.app Y x.2) from rfl]
    simp only [h]
    exact m.lifted (Y := Y) ((E.mem_lsub s).mp hx)
  natural _ _ f x := Subtype.ext (Prod.ext rfl (m.d.natural f x.val.2))

end Extension
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
