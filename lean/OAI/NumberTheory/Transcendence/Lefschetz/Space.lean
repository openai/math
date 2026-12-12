module

public import Mathlib.Topology.Category.TopCat.Basic

/-! # Families of topological spaces

This file provides a lightweight wrapper `SpaceOver` for spaces over
a topological base and their total space (`forget`), restriction
(`onSet`), fibre (`fiber`), and pullback (`probe`). These are used to
express results like monodromy for families of diagrams. -/
@[expose] public section

open CategoryTheory Topology

namespace OAI.NumberTheory.Transcendence.Betti

/-- A space over the topological base `B`. -/
structure SpaceOver (B : Type) [TopologicalSpace B] where
  X : Type
  [inst : TopologicalSpace X]
  π : C(X, B)

namespace SpaceOver

attribute [instance] inst

variable {B S T U : Type} [TopologicalSpace B] [TopologicalSpace S]
    [TopologicalSpace T] [TopologicalSpace U]
    {Y Z W : SpaceOver B}

structure Hom (Y Z : SpaceOver B) where
  hom : C(Y.X, Z.X)
  over (y : Y.X) : Z.π (hom y) = Y.π y

attribute [simp] Hom.over

instance : Category (SpaceOver B) where
  Hom := Hom
  id Y := ⟨ContinuousMap.id Y.X, fun _ ↦ rfl⟩
  comp f g := ⟨g.hom.comp f.hom, fun _ ↦ (g.over _).trans (f.over _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] lemma Hom.ext {f g : Y ⟶ Z} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] lemma id_hom : (𝟙 Y : Y ⟶ Y).hom = ContinuousMap.id _ := rfl

@[simp] lemma comp_hom (f : Y ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-! ## Functors -/

/-- Total space. -/
def forget (B : Type) [TopologicalSpace B] : SpaceOver B ⥤ TopCat where
  obj Y := .of Y.X
  map f := TopCat.ofHom f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma forget_obj : (forget B).obj Y = TopCat.of Y.X := rfl

lemma forget_map (f : Y ⟶ Z) : (forget B).map f = TopCat.ofHom f.hom := rfl

instance : (forget B).Faithful where
  map_injective := fun h ↦ Hom.ext (congrArg TopCat.Hom.hom h)

/-- Restriction over a subset `u` of the base, as a space. -/
def onSet (u : Set B) : SpaceOver B ⥤ TopCat where
  obj Y := .of {y // Y.π y ∈ u}
  map f := TopCat.ofHom
    ⟨fun y ↦ ⟨f.hom y.val, (f.over _).symm ▸ y.property⟩,
      (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma onSet_obj (u : Set B) : (onSet u).obj Y = TopCat.of {y // Y.π y ∈ u} := rfl

lemma onSet_map_val (u : Set B) (f : Y ⟶ Z) (y : (onSet u).obj Y) :
    ((onSet u).map f y).val = f.hom y.val := rfl

/-- Fibre over `b`. -/
def fiber (b : B) : SpaceOver B ⥤ TopCat := onSet {b}

lemma fiber_obj (b : B) : (fiber b).obj Y = TopCat.of {y // Y.π y = b} := rfl

lemma fiber_map_val (b : B) (f : Y ⟶ Z) (y : (fiber b).obj Y) :
    ((fiber b).map f y).val = f.hom y.val := rfl

/-- Total space pulled back to a probe `e`. -/
def probe (e : C(S, B)) : SpaceOver B ⥤ TopCat where
  obj Y := .of {p : Y.X × S // Y.π p.1 = e p.2}
  map f := TopCat.ofHom
    ⟨fun y ↦ ⟨(f.hom y.val.1, y.val.2), (f.over _).trans y.property⟩,
      (((f.hom.continuous.comp continuous_fst).prodMk
            continuous_snd).comp continuous_subtype_val).subtype_mk _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma probe_obj (e : C(S, B)) :
    (probe e).obj Y = TopCat.of {p : Y.X × S // Y.π p.1 = e p.2} := rfl

lemma probe_map_val (e : C(S, B)) (f : Y ⟶ Z) (p : (probe e).obj Y) :
    ((probe e).map f p).val = (f.hom p.val.1, p.val.2) := rfl

/-! ## Transformations -/

variable {u v w : Set B}

def onSetVal (u : Set B) : onSet u ⟶ forget B where
  app _ := TopCat.ofHom ⟨_, continuous_subtype_val⟩
  naturality _ _ _ := rfl

def onSetMap (h : u ⊆ v) : onSet u ⟶ onSet v where
  app _ := TopCat.ofHom ⟨fun y ↦ ⟨y.val, h y.property⟩, continuous_subtype_val.subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma onSetMap_val (h : u ⊆ v) : onSetMap h ≫ onSetVal v = onSetVal u := rfl

@[simp] lemma onSetMap_self : onSetMap (Set.Subset.refl u) = 𝟙 _ := rfl

@[simp] lemma onSetMap_trans (h : u ⊆ v) (k : v ⊆ w) :
    onSetMap h ≫ onSetMap k = onSetMap (h.trans k) := rfl

def fiberVal (b : B) : fiber b ⟶ forget B := onSetVal {b}

def fiberOnSet (b : B) (hb : b ∈ u) : fiber b ⟶ onSet u :=
  onSetMap (Set.singleton_subset_iff.mpr hb)

@[simp] lemma fiberOnSet_val (b : B) (hb : b ∈ u) :
    fiberOnSet b hb ≫ onSetVal u = fiberVal b := rfl

@[simp] lemma fiberOnSet_map (b : B) (hb : b ∈ u) (h : u ⊆ v) :
    fiberOnSet b hb ≫ onSetMap h = fiberOnSet b (h hb) := rfl

def probeFst (e : C(S, B)) : probe e ⟶ forget B where
  app _ := TopCat.ofHom ⟨_, continuous_subtype_val.fst⟩
  naturality _ _ _ := rfl

def probeMap (e : C(S, B)) (e' : C(T, B)) (f : C(S, T)) (hf : ∀ s, e' (f s) = e s) :
    probe e ⟶ probe e' where
  app _ := TopCat.ofHom
    ⟨fun p ↦ ⟨(p.val.1, f p.val.2), p.property.trans (hf _).symm⟩,
     (continuous_subtype_val.fst.prodMk
       (f.continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma probeMap_id (e : C(S, B)) :
    probeMap e e (ContinuousMap.id S) (fun _ ↦ rfl) = 𝟙 _ := rfl

@[simp] lemma probeMap_fst (e : C(S, B)) (e' : C(T, B)) (f : C(S, T)) (hf) :
    probeMap e e' f hf ≫ probeFst e' = probeFst e := rfl

@[simp] lemma probeMap_trans (e : C(S, B)) (e' : C(T, B)) (e'' : C(U, B))
    (f : C(S, T)) (g : C(T, U)) (hf hg) :
    probeMap e e' f hf ≫ probeMap e' e'' g hg =
      probeMap e e'' (g.comp f) (fun s ↦ (hg (f s)).trans (hf s)) := rfl

/-- Inclusion of the fibre at a point in a probe. -/
def ev (e : C(S, B)) (s : S) {b : B} (h : e s = b) : fiber b ⟶ probe e where
  app Y := TopCat.ofHom
    ⟨fun y ↦ ⟨(y.val, s), (show Y.π y.val = b from y.property).trans h.symm⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma ev_fst (e : C(S, B)) (s : S) {b : B} (h : e s = b) :
    ev e s h ≫ probeFst e = fiberVal b := rfl

@[simp] lemma ev_map (e : C(S, B)) (s : S) {b : B} (h : e s = b)
    (e' : C(T, B)) (f : C(S, T)) (hf) :
    ev e s h ≫ probeMap e e' f hf = ev e' (f s) ((hf s).trans h) := rfl

def probeOnSet (e : C(S, B)) (h : ∀ s, e s ∈ u) : probe e ⟶ onSet u where
  app _ := TopCat.ofHom
    ⟨fun p ↦ ⟨p.val.1, p.property.symm ▸ h _⟩, continuous_subtype_val.fst.subtype_mk _⟩
  naturality _ _ _ := rfl

@[simp] lemma ev_probeOnSet (e : C(S, B)) (s : S) {b : B} (h : e s = b) (hu : ∀ s, e s ∈ u) :
    ev e s h ≫ probeOnSet e hu = fiberOnSet b (h ▸ hu s) := rfl

/-! ## Change of base and constant family -/

def post (e : C(S, B)) : SpaceOver S ⥤ SpaceOver B where
  obj Y := ⟨Y.X, e.comp Y.π⟩
  map f := ⟨f.hom, fun _ ↦ congrArg e (f.over _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def baseChange (e : C(S, B)) : SpaceOver B ⥤ SpaceOver S where
  obj Y := ⟨(probe e).obj Y, ⟨_, continuous_subtype_val.snd⟩⟩
  map f := ⟨((probe e).map f).hom, fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def baseChangeFst (e : C(S, B)) : baseChange e ⋙ post e ⟶ 𝟭 _ where
  app Y := ⟨((probeFst e).app Y).hom, fun p ↦ p.property⟩
  naturality _ _ _ := rfl

def constant (B : Type) [TopologicalSpace B] : TopCat ⥤ SpaceOver B where
  obj X := ⟨X × B, ⟨_, continuous_snd⟩⟩
  map f := ⟨⟨_, (f.hom.continuous.comp continuous_fst).prodMk continuous_snd⟩, fun _ ↦ rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def constantFst (B : Type) [TopologicalSpace B] : constant B ⋙ forget B ⟶ 𝟭 _ where
  app _ := TopCat.ofHom ⟨_, continuous_fst⟩
  naturality _ _ _ := rfl

end SpaceOver
end OAI.NumberTheory.Transcendence.Betti
