module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Subspace
public import Mathlib.LinearAlgebra.Prod

/-!
# Lift extensions

Abstract interface to Paper 3 §10 (also used in Paper 2).
On a display of tests we have:
* presheaves (in application sheaves) T and D of tensor and tropical symbols, respectively;
* a real vector space P of profiles;
* a condition `Presented` on sections of T × P × D.

The extension is constructed from this data. We work with presheaves with literally
constant labels in P; the associated sheaf is understood for cohomology. A lift with
a specified constant label is required to be locally presented *with that label*,
precisely as in the associated sheaf.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open FundamentalCurve.Sites CategoryTheory

variable {k : Type} [CommRing k] {X : Display k}

universe u v

variable {F : X.Testᵒᵖ ⥤ ModuleCat.{u} ℝ} {G : X.Testᵒᵖ ⥤ ModuleCat.{v} ℝ}

/-- Pointwise product, also for unequal levels. -/
abbrev vpProd (F : X.Testᵒᵖ ⥤ ModuleCat.{u} ℝ) (G : X.Testᵒᵖ ⥤ ModuleCat.{v} ℝ) :
    X.Testᵒᵖ ⥤ ModuleCat.{max u v} ℝ where
  obj Y := ModuleCat.of ℝ (F.obj Y × G.obj Y)
  map f := ModuleCat.ofHom ((F.map f).hom.prodMap (G.map f).hom)
  map_id Y := by rw [F.map_id, G.map_id]; rfl
  map_comp f g := by rw [F.map_comp, G.map_comp]; rfl

@[simp] theorem vpProd_res {Y Z} (f : Y ⟶ Z) (x : VAt (vpProd F G) Z) :
    resm (vpProd F G) f x = (resm F f x.1, resm G f x.2) := rfl


/-- Constant presheaf. -/
abbrev vpConst (X : Display k) (P : Type u) [AddCommGroup P] [Module ℝ P] :
    X.Testᵒᵖ ⥤ ModuleCat.{u} ℝ where
  obj _ := ModuleCat.of ℝ P
  map _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem vpConst_res (P : Type u) [AddCommGroup P] [Module ℝ P]
    {Y Z : X.Test} (f : Y ⟶ Z) (x : VAt (vpConst X P) Z) :
    resm (vpConst X P) f x = (x : P) := rfl

/-- Data defining a lift extension. -/
structure Extension (X : Display k) (P : Type) [AddCommGroup P] [Module ℝ P] where
  T : VP X
  D : VP X
  present : VSub (vpProd (vpProd T (vpConst X P)) D)

namespace Extension

variable {P : Type} [AddCommGroup P] [Module ℝ P] (E : Extension X P) {Y Z : X.Test}

/-- The projected-to ambient presheaf. -/
abbrev Label := vpProd E.T (vpConst X P)

/-- The ambient presheaf of triples. -/
abbrev Triple := vpProd E.Label E.D

/-- Presented on this test (not up to localization!). -/
def Presented (t : VAt E.T Y) (p : P) (d : VAt E.D Y) : Prop :=
  ((t,p),d) ∈ E.present.on Y

/-- Membership in the lift extension; requires constant profile label. -/
def Lifted (t : VAt E.T Y) (p : P) (d : VAt E.D Y) : Prop :=
  Locally Y fun _ f => E.Presented (resm E.T f t) p (resm E.D f d)

variable {E} {t t' : VAt E.T Y} {p p' : P} {d d' : VAt E.D Y}

theorem Presented.res (h : E.Presented t p d) (f : Z ⟶ Y) :
    E.Presented (resm E.T f t) p (resm E.D f d) :=
  E.present.res f h

theorem Presented.zero (E : Extension X P) (Y) :
    E.Presented (Y := Y) 0 0 0 := (E.present.on Y).zero_mem

theorem Presented.neg (h : E.Presented t p d) : E.Presented (-t) (-p) (-d) :=
  (E.present.on Y).neg_mem h

theorem Presented.add (h : E.Presented t p d) (h' : E.Presented t' p' d') :
    E.Presented (t + t') (p + p') (d + d') :=
  (E.present.on Y).add_mem h h'

theorem Presented.sub (h : E.Presented t p d) (h' : E.Presented t' p' d') :
    E.Presented (t - t') (p - p') (d - d') :=
  (E.present.on Y).sub_mem h h'

theorem Presented.smul (c : ℝ) (h : E.Presented t p d) : E.Presented (c • t) (c • p) (c • d) :=
  (E.present.on Y).smul_mem c h

theorem Lifted.res (h : E.Lifted t p d) (f : Z ⟶ Y) :
    E.Lifted (resm E.T f t) p (resm E.D f d) :=
  (Locally.pull h f).mono fun _ _ hh => by rwa [← resm_comp_apply, ← resm_comp_apply]

theorem Lifted.zero (E : Extension X P) (Y) :
    E.Lifted (Y := Y) 0 0 0 :=
  Locally.all fun _ f => by rw [map_zero, map_zero]; exact .zero ..

theorem Lifted.neg (h : E.Lifted t p d) : E.Lifted (-t) (-p) (-d) :=
  Locally.mono h fun _ _ hh => by rw [map_neg, map_neg]; exact hh.neg

theorem Lifted.add (h : E.Lifted t p d) (h' : E.Lifted t' p' d') :
    E.Lifted (t + t') (p + p') (d + d') :=
  (Locally.and h h').mono fun _ _ hh => by rw [map_add, map_add]; exact hh.1.add hh.2

theorem Lifted.sub (h : E.Lifted t p d) (h' : E.Lifted t' p' d') :
    E.Lifted (t - t') (p - p') (d - d') :=
  (Locally.and h h').mono fun _ _ hh => by rw [map_sub, map_sub]; exact hh.1.sub hh.2

theorem Lifted.smul (c : ℝ) (h : E.Lifted t p d) : E.Lifted (c • t) (c • p) (c • d) :=
  Locally.mono h fun _ _ hh => by rw [map_smul, map_smul]; exact hh.smul c

theorem lifted_iff :
    E.Lifted t p d ↔ Locally Y fun _ f => E.Presented (resm E.T f t) p (resm E.D f d) :=
  Iff.rfl

theorem Presented.lifted (h : E.Presented t p d) : E.Lifted t p d :=
  Locally.all fun _ f => h.res f

theorem Lifted.locality
    (h : Locally Y fun _ f => E.Lifted (resm E.T f t) p (resm E.D f d)) :
    E.Lifted t p d :=
  h.bind fun _ _ hh => Locally.mono hh fun _ _ hh => by rwa [resm_comp_apply, resm_comp_apply]

variable (E)

/-- Subpresheaf setting the label to zero. -/
def asub : VSub E.D where
  on _ :=
    { carrier := {d | E.Lifted 0 0 d}
      zero_mem' := Lifted.zero E _
      add_mem' := fun h h' => by
        simpa only [add_zero] using! Lifted.add h h'
      smul_mem' := fun c _ h => by
        simpa only [smul_zero] using! Lifted.smul c h }
  res _ _ f _ h := by simpa only [map_zero] using! Lifted.res h f

/-- Whole extension. -/
def csub : VSub E.Triple where
  on _ :=
    { carrier := {x | E.Lifted x.1.1 x.1.2 x.2}
      zero_mem' := Lifted.zero E _
      add_mem' := fun h h' => Lifted.add h h'
      smul_mem' := fun c _ h => Lifted.smul c h }
  res _ _ f _ h := Lifted.res h f

/-- Subpresheaf setting the profile (not the tensor) to zero. -/
def c₀sub : VSub (vpProd E.T E.D) where
  on _ :=
    { carrier := {x | E.Lifted x.1 0 x.2}
      zero_mem' := Lifted.zero E _
      add_mem' := fun h h' => by
        simpa only [add_zero] using! Lifted.add h h'
      smul_mem' := fun c _ h => by
        simpa only [smul_zero] using! Lifted.smul c h }
  res _ _ f _ h := Lifted.res h f

/-- Label locally has a lift. -/
def Lifts (t : VAt E.T Y) (p : P) : Prop :=
  Locally Y fun _ f => ∃ d, E.Lifted (resm E.T f t) p d

variable {E}

theorem Lifted.lifts (h : E.Lifted t p d) : E.Lifts t p :=
  Locally.all fun _ f => ⟨_, h.res f⟩

theorem Lifts.res (h : E.Lifts t p) (f : Z ⟶ Y) : E.Lifts (resm E.T f t) p :=
  (Locally.pull h f).mono fun _ _ hh => by rwa [← resm_comp_apply]

theorem Lifts.add (h : E.Lifts t p) (h' : E.Lifts t' p') : E.Lifts (t+t') (p+p') :=
  (Locally.and h h').mono fun _ _ ⟨⟨_,h₁⟩, ⟨_,h₂⟩⟩ => by
    rw [map_add]
    exact ⟨_, h₁.add h₂⟩

theorem Lifts.smul (c : ℝ) (h : E.Lifts t p) : E.Lifts (c • t) (c • p) :=
  Locally.mono h fun _ _ ⟨_,h⟩ => by rw [map_smul]; exact ⟨_,h.smul _⟩

variable (E)

/-- Liftable labels. -/
def bsub : VSub E.Label where
  on _ :=
    { carrier := {x | E.Lifts x.1 x.2}
      zero_mem' := (Lifted.zero E _).lifts
      add_mem' := fun h h' => Lifts.add h h'
      smul_mem' := fun c _ h => Lifts.smul c h }
  res _ _ f _ h := Lifts.res h f

/-- Kernel sheaf (coefficient presheaf). -/
abbrev A := E.asub.pre

/-- Liftable label presheaf. -/
abbrev B := E.bsub.pre

/-- Lift presheaf. -/
abbrev C := E.csub.pre

/-- Zero-profile lift presheaf. -/
abbrev C₀ := E.c₀sub.pre

theorem mem_asub {d} :
    d ∈ E.asub.on Y ↔ E.Lifted 0 0 d := Iff.rfl

theorem mem_bsub {x} :
    x ∈ E.bsub.on Y ↔ E.Lifts x.1 x.2 := Iff.rfl

theorem mem_csub {x} :
    x ∈ E.csub.on Y ↔ E.Lifted x.1.1 x.1.2 x.2 := Iff.rfl

theorem mem_c₀sub {x} :
    x ∈ E.c₀sub.on Y ↔ E.Lifted x.1 0 x.2 := Iff.rfl

end Extension
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
