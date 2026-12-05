module

public import OAI.Yamabe.Cohomology.CochainComplex
public import Mathlib.Topology.Sets.Opens

namespace OAI

/-! Presheaves of total complexes. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier
open TopologicalSpace

/-- A presheaf of total complexes on opens. -/
structure Presheaf.{v,u} (X : Type u) [TopologicalSpace X] where
  sections : Opens X → RationalComplex.{v}
  res : ∀ {U V : Opens X}, V ≤ U → (sections U).Hom (sections V)
  self (U : Opens X) (a : sections U) : res (le_refl U) a = a
  trans {U V W : Opens X} (e : V ≤ U) (f : W ≤ V) (a : sections U) :
    res f (res e a) = res (f.trans e) a

namespace Presheaf

variable {X : Type*} [TopologicalSpace X]

instance : CoeFun (Presheaf X) (fun _ => Opens X → RationalComplex) := ⟨sections⟩

attribute [simp] self trans

variable (F : Presheaf X) {U V W : Opens X}

@[simp] theorem self_h (U : Opens X) (a : (F U).H) :
    (F.res (le_refl U)).onCohomology a = a := by
  rw [RationalComplex.Hom.ext (F.res (le_refl U)) (.id _) (F.self U)]
  exact RationalComplex.Hom.id_h _

@[simp] theorem trans_h (e : V ≤ U) (f : W ≤ V) (a : (F U).H) :
    (F.res f).onCohomology ((F.res e).onCohomology a) = (F.res (f.trans e)).onCohomology a := by
  rw [← RationalComplex.Hom.comp_h, RationalComplex.Hom.ext ((F.res f).comp (F.res e)) _ (F.trans e f)]

/-- Natural transformation by degree-zero cochain maps. -/
structure Map (G : Presheaf X) where
  onSections : ∀ U, (F U).Hom (G U)
  comm {U V : Opens X} (e : V ≤ U) (a : F U) : G.res e (onSections U a) = onSections V (F.res e a)

namespace Map
variable {F} {G : Presheaf X} {K : Presheaf X}
instance : CoeFun (F.Map G) (fun _ => ∀ U, (F U).Hom (G U)) := ⟨Map.onSections⟩

theorem comm_h (f : F.Map G) (e : V ≤ U) (a : (F U).H) :
    (G.res e).onCohomology ((f U).onCohomology a) = (f V).onCohomology ((F.res e).onCohomology a) := by
  rw [← RationalComplex.Hom.comp_h, ← RationalComplex.Hom.comp_h]
  rw [RationalComplex.Hom.ext ((G.res e).comp (f U)) ((f V).comp (F.res e)) (f.comm e)]

def comp (g : G.Map K) (f : F.Map G) : F.Map K where
  onSections U := (g U).comp (f U)
  comm e a := by simp [Map.comm]

def id (F : Presheaf X) : F.Map F where
  onSections _ := .id _
  comm _ _ := rfl

def QuasiIso (f : F.Map G) : Prop := ∀ U, (f U).QuasiIso

end Map

/-- Flabby sheaf property (on the total cochain space). -/
structure Flabby : Prop where
  surj {U V : Opens X} (e : V ≤ U) : Function.Surjective (F.res e)
  ext {U : Opens X} (a b : F U)
    (h : ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, F.res e a = F.res e b) : a = b
  glue {U : Opens X} (V : U → Opens X) (hx : ∀ x, x.val ∈ V x) (e : ∀ x, V x ≤ U)
    (a : ∀ x, F (V x))
    (h : ∀ x y, F.res (inf_le_left (b := V y)) (a x) = F.res inf_le_right (a y)) :
    ∃ b : F U, ∀ x, F.res (e x) b = a x

/-- A uniform lower bound for cohomology on opens. -/
def BoundedBelow : Prop := ∃ n : ℤ, ∀ U, ∀ i < n, (F U).Vanishes i

/-- Vanishing on all opens in degree `n`. -/
def Vanishes (n : ℤ) : Prop := ∀ U, (F U).Vanishes n

namespace Flabby
variable {F}

theorem glue' (hf : F.Flabby) {ι : Type*} (V : ι → Opens X)
    (cover : ∀ x ∈ U, ∃ i, x ∈ V i) (e : ∀ i, V i ≤ U)
    (a : ∀ i, F (V i))
    (h : ∀ i j, F.res (inf_le_left (b := V j)) (a i) = F.res inf_le_right (a j)) :
    ∃ b : F U, ∀ i, F.res (e i) b = a i := by
  choose j hj using show ∀ x : U, ∃ i, x.val ∈ V i from fun x => cover x x.property
  obtain ⟨b,hb⟩ := hf.glue (fun x => V (j x)) hj (fun x => e _)
    (fun x => a (j x)) (fun x y => h _ _)
  refine ⟨b, fun i => hf.ext _ _ ?_⟩
  intro x hx
  let y : U := ⟨x,e i hx⟩
  refine ⟨V i ⊓ V (j y), ⟨hx,hj y⟩, inf_le_left, ?_⟩
  rw [h i (j y), ← hb y, F.trans, F.trans]
end Flabby

section
variable {Y : Type*} [TopologicalSpace Y]

/-- Pushforward to opens on another space. -/
def push (f : C(X,Y)) : Presheaf Y where
  sections U := F (Opens.comap f U)
  res e := F.res fun _ h => e h
  self _ := F.self _
  trans _ _ := F.trans _ _

def Map.push {F : Presheaf X} {G : Presheaf X} (g : F.Map G) (f : C(X,Y)) :
    (F.push f).Map (G.push f) where
  onSections U := g (Opens.comap f U)
  comm _ := g.comm _

variable {F}

theorem Flabby.push (hf : F.Flabby) (f : C(X,Y)) : (F.push f).Flabby where
  surj _ := hf.surj _
  ext a b h := by
    refine hf.ext _ _ (fun x hx => ?_)
    obtain ⟨V,hV,e,r⟩ := h (f x) hx
    exact ⟨Opens.comap f V, hV, fun _ hx => e hx, r⟩
  glue {U} V hx e a h := by
    have cv : ∀ x ∈ Opens.comap f U, ∃ i, x ∈ Opens.comap f (V i) :=
      fun x hx' => ⟨⟨f x,hx'⟩,hx _⟩
    exact hf.glue' _ cv (fun i _ hx' => e i hx') a h

theorem BoundedBelow.push (hf : F.BoundedBelow) (f : C(X,Y)) : (F.push f).BoundedBelow :=
  let ⟨n,h⟩ := hf
  ⟨n, fun U => h (Opens.comap f U)⟩
end

end Presheaf
end Yamabe.Cohomology.AlexanderSpanier

end

end

end OAI
