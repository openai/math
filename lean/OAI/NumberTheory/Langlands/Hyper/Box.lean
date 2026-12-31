module

public import OAI.NumberTheory.Langlands.Hyper.Pull
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Diagram on intervals of finite subsets (P3 §22)

A variation on taking chains for the simplex. We'll use contractions to any vertex,
controlling how the carrier changes. Also: action of transformations on roofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

/-- Interval of finite nonempty subsets. Arrows are reverse containment of intervals. -/
structure Box : Type 1 where
  core : Finset ℕ
  face : Finset ℕ
  inhabited : core.Nonempty
  subset : core ⊆ face

namespace Box

instance : Preorder Box where
  le p q := p.core ⊆ q.core ∧ q.face ⊆ p.face
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ pq qr := ⟨pq.1.trans qr.1,qr.2.trans pq.2⟩

lemma face_mono {p q : Box} (u : p ⟶ q) : q.face ⊆ p.face := (leOfHom u).2

def apex (a : ℕ) : Box :=
  ⟨{a}, {a}, Finset.singleton_nonempty _, le_rfl⟩

variable (a : ℕ)

/-- Endofunctor controlling growth of faces. -/
structure Bend (a : ℕ) where
  F : Box ⥤ Box
  growth (p : Box) : (F.obj p).face ⊆ insert a p.face

def start : Bend a := ⟨𝟭 _, fun _ => Finset.subset_insert ..⟩

def star : Bend a :=
  ⟨(Functor.const _).obj (apex a), fun _ =>
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)⟩

lemma contract {Y : Type*} (f : Bend a → Y)
    (h : ∀ S T, (S.F ⟶ T.F) → f S = f T) :
    f (start a) = f (star a) := by
  let A (p : Box) := Box.mk p.core (insert a p.face) p.inhabited
    (p.subset.trans (Finset.subset_insert ..))
  let B (p : Box) := Box.mk (insert a p.core) (insert a p.face)
    (Finset.insert_nonempty ..) (Finset.insert_subset_insert _ p.subset)
  let C (p : Box) := Box.mk {a} (insert a p.face) (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have ma : Monotone A := fun _ _ u => ⟨u.1,Finset.insert_subset_insert _ u.2⟩
  have mb : Monotone B := fun _ _ u =>
    ⟨Finset.insert_subset_insert _ u.1,Finset.insert_subset_insert _ u.2⟩
  have mc : Monotone C := fun _ _ u => ⟨le_rfl,Finset.insert_subset_insert _ u.2⟩
  have k (S T : Bend a) (e : ∀ p, S.F.obj p ≤ T.F.obj p) : f S = f T :=
    h S T ⟨fun p => homOfLE (e p),fun _ _ _ => Subsingleton.elim ..⟩
  calc
    f (start a) = f ⟨ma.functor,fun _ => le_rfl⟩ := by
      symm
      exact k _ _ (fun _ => ⟨le_rfl,Finset.subset_insert ..⟩)
    _ = f ⟨mb.functor,fun _ => le_rfl⟩ := k _ _ (fun _ => ⟨Finset.subset_insert ..,le_rfl⟩)
    _ = f ⟨mc.functor,fun _ => le_rfl⟩ := by
      symm
      exact k _ _ fun _ => ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..),le_rfl⟩
    _ = f (star a) := k _ _ (fun _ => ⟨le_rfl,
      Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..)⟩)

end Box

variable {k : Type} [Field k] {C D : Type 1} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F G : D ⥤ C} {V : Coeff k C} {W : Coeff k D} {m : ℤ}

lemma Lifts.bot (F : D ⥤ C) : Lifts F ⊥ ⊥ := by
  intro X S hs
  rw [GrothendieckTopology.bot_covering.mp hs]
  exact GrothendieckTopology.top_mem ..

def Coeff.transition (V : Coeff k C) (α : F ⟶ G) :
    Cycle (V.pull G) (V.pull F) 0 :=
  .mk (fun X => V.res (α.app X)) (by
      intro X Y u x
      change V.res (F.map u) _ = V.res _ (V.res (G.map u) _)
      rw [← V.res_comp, α.naturality,V.res_comp])
    (fun _ => V.degree_res _) (fun _ => V.d_res _)

/-- Restriction of a scalar resolution. -/
abbrev Res.diagram (R : Res J (scalars k C)) (hf : Lifts F K J) : Res K (scalars k D) :=
  R.pull hf

variable {R : Res J (scalars k C)}

def Res.transition (R : Res J (scalars k C)) (hf : Lifts F K J) (hg : Lifts G K J)
    (α : F ⟶ G) : (R.diagram hg).Map (R.diagram hf) where
  hom := R.toCoeff.transition α
  over X x := R.ε_res (α.app X) x

lemma H.transition (hf : Lifts F K J) (hg : Lifts G K J)
    (f : Cycle (R.toCoeff.pull F) W m) (g : Cycle (R.toCoeff.pull G) W m)
    (α : F ⟶ G) (h : ∀ X x, f.app X (R.res (α.app X) x) = g.app X x) :
    H.roof (R.diagram hf) f = H.roof (R.diagram hg) g := by
  rw [← H.roof_refine (R.transition hf hg α) f]
  exact H.roof_congr rfl h

namespace Box

abbrev Resolution (k : Type) [Field k] := Res ⊥ (scalars k Box)

abbrev along (R : Resolution k) {a : ℕ} (S : Bend a) := R.diagram (Lifts.bot S.F)

lemma contract_roof (R : Resolution k) (a : ℕ) {W : Coeff k Box}
    (f : ∀ S : Bend a, Cycle (R.toCoeff.pull S.F) W m)
    (h : ∀ (S T : Bend a) (α : S.F ⟶ T.F) X x,
      (f S).app X (R.res (α.app X) x) = (f T).app X x) :
    H.roof R (f (start a)) = H.roof (along R (star a)) (f (star a)) :=
  contract a (fun S => H.roof (along R S) (f S)) fun _ _ α =>
    H.transition _ _ _ _ α (h _ _ α)

end Box
end OAI.NumberTheory.Langlands.Hyper
