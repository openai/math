module

public import OAI.NumberTheory.Transcendence.Geo.Along.Pull
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Extend

/-!
# Filtered comparison diagrams

`FilTest` presents subgroups on cohomology of a diagram of
complexes via maps

    P → target ← level w.

No hypotheses (usually the left arrow is a quasi-iso). This
is for defining and proving functorialities of weight filtrations,
including passing from the smooth basis.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne
open Cx (NatX PairingF)

universe u

/-- Diagram presenting a filtration (not required to be monotone here). -/
structure FilTest {J : Type*} [Category* J] (P : J ⥤ Cx) where
  target : J ⥤ Cx.{u}
  level : ℤ → J ⥤ Cx.{u}
  via : NatX P target
  inc (w : ℤ) : NatX (level w) target

namespace FilTest


variable {I : Type*} {J : Type*} [Category* I] [Category* J]

section
variable {P : J ⥤ Cx}

@[implicit_reducible]
def pre (X : FilTest P) (F : I ⥤ J) : FilTest (F ⋙ P) where
  target := F ⋙ X.target
  level w := F ⋙ X.level w
  via := X.via.whisker F
  inc w := (X.inc w).whisker F

def Increasing (X : FilTest P) : Prop :=
  ∀ w : ℤ, ∃ up : NatX (X.level (w-1)) (X.level w), (X.inc w).comp up = X.inc (w-1)



def Maps {Q : J ⥤ Cx} (X : FilTest P) (Y : FilTest Q) (f : NatX P Q) : Prop :=
  ∃ g : NatX X.target Y.target,
    g.comp X.via = Y.via.comp f ∧
    ∀ w : ℤ, ∃ h : NatX (X.level w) (Y.level w), g.comp (X.inc w) = (Y.inc w).comp h

def Pairs {Q : J ⥤ Cx} {R : J ⥤ Cx} (X : FilTest P) (Y : FilTest Q) (Z : FilTest R)
    (p : PairingF P Q R) : Prop :=
  ∃ q : PairingF X.target Y.target Z.target,
    p.Maps q X.via Y.via Z.via ∧
    ∀ a b : ℤ, ∃ r : PairingF (X.level a) (Y.level b) (Z.level (a+b)),
      r.Maps q (X.inc a) (Y.inc b) (Z.inc (a+b))

end

section Through

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]

def through (f : A →+ C) (g : B →+ C) : AddSubgroup A := g.range.comap f

lemma mem_through {f : A →+ C} {g : B →+ C} {x : A} :
    x ∈ through f g ↔ ∃ y, f x = g y :=
  exists_congr fun _ => eq_comm

lemma through_map {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A →+ C} {g : B →+ C} {f' : A' →+ C'} {g' : B' →+ C'}

    {a : A → A'} {b : B → B'} {c : C → C'}
    (h : ∀ x, c (f x) = f' (a x)) (k : ∀ y, c (g y) = g' (b y))
    {x} (hx : x ∈ through f g) : a x ∈ through f' g' := by
  obtain ⟨y, e⟩ := mem_through.mp hx
  exact mem_through.mpr ⟨b y, by rw [← h, e, k]⟩

lemma through_iff {A' B' C' : Type*} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    {f : A →+ C} {g : B →+ C} {f' : A' →+ C'} {g' : B' →+ C'}
    {a : A → A'} {b : B → B'} {c : C → C'}
    (h : ∀ x, c (f x) = f' (a x)) (k : ∀ y, c (g y) = g' (b y))
    (hb : Function.Surjective b) (hc : Function.Injective c)
    (x) : a x ∈ through f' g' ↔ x ∈ through f g := by
  rw [mem_through, mem_through, hb.exists]
  exact exists_congr fun y => by rw [← h, ← k, hc.eq_iff]

end Through

section Coh

open Cell

variable {P : Jᵒᵖ ⥤ Cx} {Q : Jᵒᵖ ⥤ Cx}
    (X : FilTest P) (A : Cell J) (i w : ℤ)

def onCoh : AddSubgroup ((A.coh P).H i) :=
  through ((A.cohNat X.via).H i) ((A.cohNat (X.inc w)).H i)


variable {A i w}

lemma pull_mem {B : Cell J} (f : B ⟶ A) {x} (hx : x ∈ X.onCoh A i w) :
    (pull P f).H i x ∈ X.onCoh B i w :=
  through_map
    (Cx.square_H_apply (i := i) (cohNat_naturality X.via f))
    (Cx.square_H_apply (i := i) (cohNat_naturality (X.inc w) f)) hx

lemma shift_mem_iff {d j : ℤ} (e : d+j=i) (x) :
    A.HShift P e x ∈ X.onCoh A j w ↔ x ∈ X.onCoh (A.shift d) i w :=
  through_iff (HShift_nat _ e X.via) (HShift_nat _ e (X.inc w))
    (A.HShift _ e).surjective (A.HShift _ e).injective x

lemma map_mem_iff (F : I ⥤ J) (B : Cell I) (x) :
    (B.cohMapIso F P).hom.H i x ∈ (X.pre F.op).onCoh B i w ↔
      x ∈ X.onCoh (B.map F) i w :=
  through_iff (Cx.square_H_apply (i := i) (cohMapIso_nat F _ X.via))
    (Cx.square_H_apply (i := i) (cohMapIso_nat F _ (X.inc w)))
    (Cx.isoHEquiv _ _).surjective (Cx.isoHEquiv _ _).injective x


lemma single_mem_iff (j : J) (x) :
    x ∈ X.onCoh (single j) i w ↔
      (cohSingleIso P j).hom.H i x ∈
        through ((X.via.app (op j)).H i) (((X.inc w).app (op j)).H i) :=
  (through_iff (Cx.square_H_apply (cohSingleIso_nat _ X.via j))
    (Cx.square_H_apply (cohSingleIso_nat _ (X.inc w) j))
    (Cx.isoHEquiv _ _).surjective (Cx.isoHEquiv _ _).injective x).symm

variable {X}

lemma Maps.onCoh {Y : FilTest Q} {f : NatX P Q} (h : X.Maps Y f)
    {x} (hx : x ∈ X.onCoh A i w) :
    (A.cohNat f).H i x ∈ Y.onCoh A i w := by
  obtain ⟨g,e,r⟩ := h
  obtain ⟨u,p⟩ := r w
  exact through_map (b := (A.cohNat u).H i) (c := (A.cohNat g).H i)
    (Cx.square_H_apply (by rw [← A.cohNat_comp, ← A.cohNat_comp, e]))
    (Cx.square_H_apply (by rw [← A.cohNat_comp, ← A.cohNat_comp, p])) hx


lemma Increasing.onCoh (h : X.Increasing) : Monotone (X.onCoh A i) := by
  suffices ∀ w, X.onCoh A i (w-1) ≤ X.onCoh A i w from
    monotone_int_of_le_succ fun w => by simpa using this (w+1)
  rintro w x ⟨y,e⟩
  obtain ⟨u,p⟩ := h w
  exact ⟨(A.cohNat u).H i y, by rw [← e, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← A.cohNat_comp, p]⟩

end Coh

attribute [local implicit_reducible] SFT.baseChangeFunctor

lemma Maps.along {S T : Scheme} {u : S ⟶ T}
    {P : (SFT T)ᵒᵖ ⥤ Cx} {Q : (SFT S)ᵒᵖ ⥤ Cx}
    {X : FilTest P} {Y : FilTest Q} {f : NatX P ((SFT.baseChangeFunctor u).op ⋙ Q)}
    (h : X.Maps (Y.pre _) f)
    {A B} (a : Cell.Along B A u) {i w x} (hx : x ∈ X.onCoh A i w) :
    (a.pull f).H i x ∈ Y.onCoh B i w := by
  obtain ⟨g,e,r⟩ := h
  obtain ⟨k,p⟩ := r w
  exact through_map
    (Cx.square_H_apply (a.pull_square f g X.via Y.via
      (fun j => congrArg (fun v => NatX.app v (op j)) e.symm)).symm)
    (Cx.square_H_apply (a.pull_square k g (X.inc w) (Y.inc w)
      (fun j => congrArg (fun v => NatX.app v (op j)) p.symm)).symm) hx


/-! ### Test on valuation extension -/

attribute [local irreducible] extend

variable {K L : Type} [Field K] [Field L]
    {P : (SchFT K)ᵒᵖ ⥤ Cx} {Q : (SchFT K)ᵒᵖ ⥤ Cx}
    {X : FilTest (restrictBasis P)}

@[implicit_reducible]
def extended (X : FilTest (restrictBasis P)) : FilTest P where
  target := extend X.target
  level w := extend (X.level w)
  via := (extendMap X.via).comp (fullUnit P)
  inc w := extendMap (X.inc w)

lemma Increasing.extended (h : X.Increasing) : X.extended.Increasing := by
  intro w
  obtain ⟨u,e⟩ := h w
  exact ⟨extendMap u, (extendMap_comp _ _).symm.trans (congrArg extendMap e)⟩

lemma Maps.extended {Y : FilTest (restrictBasis Q)} {f : NatX P Q}
    (h : X.Maps Y (restrictMap f)) :
    X.extended.Maps Y.extended f := by
  obtain ⟨g,e,r⟩ := h
  refine ⟨extendMap g, ?_, fun w => ?_⟩
  · change (extendMap g).comp ((extendMap X.via).comp (fullUnit P)) =
      ((extendMap Y.via).comp (fullUnit Q)).comp f
    rw [← NatX.comp_assoc, ← extendMap_comp, e, extendMap_comp, NatX.comp_assoc,
      fullUnit_naturality, NatX.comp_assoc]
  obtain ⟨u,p⟩ := r w
  exact ⟨extendMap u, (extendMap_comp _ _).symm.trans
    ((congrArg extendMap p).trans (extendMap_comp _ _))⟩


attribute [local implicit_reducible] SnPair.baseChangeFunctor SnPair.openF

lemma Maps.extended_over {Q : (SchFT L)ᵒᵖ ⥤ Cx} {Y : FilTest (restrictBasis Q)}
    {σ : K →+* L} {f : SchemeOver σ P Q}
    (h : X.Maps (Y.pre _) (restrictOver f)) :
    X.extended.Maps (Y.extended.pre _) f := by
  obtain ⟨g,e,r⟩ := h
  refine ⟨extendOver σ g, ?_, fun w => ?_⟩
  · have sq : (extendOver σ g).comp (extendMap X.via) =
          ((extendMap Y.via).whisker _).comp (extendOver σ (restrictOver f)) :=
      NatX.ext fun j => (extendOver_square (restrictOver f) g X.via Y.via
        (fun i => congrArg (fun k => NatX.app k (op i)) e.symm) j.unop).symm
    change (extendOver σ g).comp ((extendMap X.via).comp (fullUnit P)) =
      (((extendMap Y.via).whisker _).comp ((fullUnit Q).whisker _)).comp f
    rw [← NatX.comp_assoc, sq, NatX.comp_assoc, extendOver_fullUnit, NatX.comp_assoc]
  obtain ⟨u,p⟩ := r w
  exact ⟨extendOver σ u, NatX.ext fun j => (extendOver_square u g (X.inc w) (Y.inc w)
    (fun i => congrArg (fun k => NatX.app k (op i)) p.symm) j.unop).symm⟩


variable (X)

lemma unit_via :
    (unit X.target).comp X.via = restrictMap X.extended.via := by
  rw [← unit_naturality, ← restrict_fullUnit P]
  rfl

open Cell

lemma mem_extended_pre_iff (A : Cell (SNC K)) (i w : ℤ)
    (h : Function.Injective ((A.cohNat (unit X.target)).H i))
    (k : Function.Surjective ((A.cohNat (unit (X.level w))).H i))
    (x) :
    x ∈ (X.extended.pre (SnPair.openF _).op).onCoh A i w ↔ x ∈ X.onCoh A i w :=
  through_iff (a := id) (fun x => by
      rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← A.cohNat_comp, unit_via]; rfl)
    (Cx.square_H_apply (by
      rw [← A.cohNat_comp, ← A.cohNat_comp, ← unit_naturality]; rfl)) k h x

lemma mem_extended_iff (A : Cell (SNC K)) (i w : ℤ)
    (h : Function.Injective ((A.cohNat (unit X.target)).H i))
    (k : Function.Surjective ((A.cohNat (unit (X.level w))).H i))
    (x) :
    x ∈ X.extended.onCoh (A.map (SnPair.openF _)) i w ↔
      (A.cohMapIso (SnPair.openF _) P).hom.H i x ∈ X.onCoh A i w :=
  (X.extended.map_mem_iff _ A x).symm.trans (X.mem_extended_pre_iff A i w h k _)

end FilTest

end OAI.NumberTheory.Transcendence.Deligne
