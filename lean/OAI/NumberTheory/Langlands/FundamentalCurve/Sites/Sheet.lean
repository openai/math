module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.TransLaw
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Finite sets of sheets
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

/-- Discrete permutations. -/
def Shuffle (S : Type) := Equiv.Perm S

variable {S T U V : Type}

namespace Shuffle

instance : Group (Shuffle S) := inferInstanceAs (Group (Equiv.Perm S))
instance : TopologicalSpace (Shuffle S) := ⊥
instance : DiscreteTopology (Shuffle S) := ⟨rfl⟩
instance : EquivLike (Shuffle S) S S := inferInstanceAs (EquivLike (Equiv.Perm S) S S)

def ofPerm (p : Equiv.Perm S) : Shuffle S := p
def toPerm (p : Shuffle S) : Equiv.Perm S := p

@[ext] theorem ext {p q : Shuffle S} (h : ∀ s, p s = q s) : p = q := DFunLike.ext _ _ h

@[simp] theorem ofPerm_apply (p : Equiv.Perm S) (s) : ofPerm p s = p s := rfl
@[simp] theorem toPerm_apply (p : Shuffle S) (s) : p.toPerm s = p s := rfl
@[simp] theorem one_apply (s : S) : (1 : Shuffle S) s = s := rfl
@[simp] theorem mul_apply (p q : Shuffle S) (s) : (p*q) s = p (q s) := rfl
@[simp] theorem inv_apply_apply (p : Shuffle S) (s) : p⁻¹ (p s) = s := by
  rw [← mul_apply, inv_mul_cancel, one_apply]
@[simp] theorem apply_inv_apply (p : Shuffle S) (s) : p (p⁻¹ s) = s := by
  rw [← mul_apply, mul_inv_cancel, one_apply]

end Shuffle

theorem locallyDiscrete {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] {f : A → B} (h : Continuous f) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_continuous _).mpr h

theorem continuous_read {A B I : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → I → B} (hf : Continuous f) {i : A → I} (hi : IsLocallyConstant i) :
    Continuous (fun x => f x (i x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((continuous_apply (i x)).comp hf).continuousAt.congr
    ((hi.eventually_eq x).mono fun y e => congrArg (f y) e.symm)

/-- Framed cover on sheets S (our finite étale covers take S finite). -/
abbrev Sheet (D : Display k) (S : Type) := TransLaw D (Shuffle S)

/-- A morphism of framed covers in these coordinates. -/
@[ext]
structure SheetMap (P : Sheet D S) (Q : Sheet D T) where
  val (X : D.Test) : X.base.space → S → T
  locally (X : D.Test) : IsLocallyConstant (val X)
  natural {X Y : D.Test} (f : X ⟶ Y) (x s) :
    val X x (P.trans f x s) = Q.trans f x (val Y (locMap f x) s)

variable {P : Sheet D S} {Q : Sheet D T} {R : Sheet D U} {R' : Sheet D V}

namespace SheetMap

@[simps] def id (P : Sheet D S) : SheetMap P P where
  val _ _ s := s
  locally _ := .const _
  natural _ _ _ := rfl

@[simps] def comp (b : SheetMap Q R) (a : SheetMap P Q) : SheetMap P R where
  val X x s := b.val X x (a.val X x s)
  locally X := ((b.locally X).prodMk (a.locally X)).comp (fun p => p.1 ∘ p.2)
  natural _ _ _ := by rw [a.natural,b.natural]

theorem id_comp (a : SheetMap P Q) : (id Q).comp a = a := rfl
theorem comp_id (a : SheetMap P Q) : a.comp (id P) = a := rfl
theorem assoc (c : SheetMap R R') (b : SheetMap Q R) (a : SheetMap P Q) :
    (c.comp b).comp a = c.comp (b.comp a) := rfl

def pull (a : SheetMap P Q) (F : DisplayMap E D) :
    SheetMap (P.pull F) (Q.pull F) where
  val X := a.val (F.obj X)
  locally X := a.locally (F.obj X)
  natural f x s := by
    have e := a.natural (F.map f) x s
    rw [locMap_map] at e
    exact e

/-- Change of frame (invertible by using the inverse frame). -/
@[simps] def change {P' : Sheet D S} (a : P.Hom P') : SheetMap P P' where
  val X x := a.val X x
  locally X := (locallyDiscrete (a.val X).continuous).comp (fun p => ⇑p)
  natural f x s := DFunLike.congr_fun (a.natural f x) s

end SheetMap

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- Continuous action on sheets (finite S). -/
abbrev Sheeting (G : Type) [Group G] [TopologicalSpace G] (S : Type) :=
  G →ₜ* Shuffle S

/-- Equivariant map of sheet sets. -/
def SheetEquivariance (σ : Sheeting G S) (τ : Sheeting G T) (f : S → T) : Prop :=
  ∀ g s, f (σ g s) = τ g (f s)

variable {σ : Sheeting G S} {τ : Sheeting G T} {σ' : Sheeting G U}

namespace SheetEquivariance

theorem id (σ : Sheeting G S) : SheetEquivariance σ σ id := fun _ _ => rfl

theorem comp {f : S → T} {g : T → U} (hg : SheetEquivariance τ σ' g)
    (hf : SheetEquivariance σ τ f) : SheetEquivariance σ σ' (g ∘ f) :=
  fun _ _ => (congrArg g (hf _ _)).trans (hg _ _)

theorem pull {f : S → T} (h : SheetEquivariance σ τ f) (φ : H →ₜ* G) :
    SheetEquivariance (σ.comp φ) (τ.comp φ) f := fun _ => h _

/-- Associated map (identities and composition preserved definitionally). -/
@[simps]
def sheet {f : S → T} (h : SheetEquivariance σ τ f) (L : TransLaw D G) :
    SheetMap (L.push σ) (L.push τ) where
  val _ _ := f
  locally _ := .const _
  natural _ _ := h _

end SheetEquivariance

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
