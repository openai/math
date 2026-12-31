module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenPin
import OAI.NumberTheory.Langlands.TriCat.CuffCut

/-!
# Factoring bandings through pinned transformations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Widen

open CategoryTheory DG TriCat Graph

variable {G : Graph} {C : DGCat.{0}} [Stable C] {X Y Z : G.Rep C.Obj}

/-- Choose any price per pair (independent of other pairs). -/
def Jointly (X : G.Rep C.Obj) (R : Price C.triCat → Prop := fun _ => True) : Prop :=
  ∀ i j, ∃ (P : Price C.triCat) (a : ℝ),
    P.Ioc a (a + 1) (X.obj i) ∧ P.Ioc a (a + 1) (X.obj j) ∧ R P

lemma Jointly.relax {R} (h : Jointly X R) : Jointly X := by
  intro i j
  obtain ⟨_, _, hi, hj, _⟩ := h i j
  exact ⟨_, _, hi, hj, trivial⟩

variable {q : X ⟶ Y} {r : X ⟶ Z}

lemma Banding.ext (h : Banding q) (k : Banding r) (m : Jointly X)
    {f g : Y ⟶ Z} (eq : q ≫ f = q ≫ g) : f = g := by
  apply Rep.hom_ext
  intro i
  obtain ⟨_, _, hi, _, _⟩ := m i i
  apply (h i).cancel hi.1 ((k i).low hi.2)
  exact congrArg (fun (u : X ⟶ Z) => u.app i) eq

/-- A pinning with a specified class of loops that act as zero on the target. -/
def Knob (q : X ⟶ Y) (Z : G.Rep C.Obj) : Prop :=
  ∀ i, ∃ e : G.edge i i, Cuff (C := C.triCat) (X.map e) (q.app i) ∧ Z.map e = 0

namespace Knob

lemma pinned (h : Knob q Z) : Pinned q := by
  intro i
  obtain ⟨_, k, _⟩ := h i
  exact ⟨_, k⟩

lemma banding (h : Knob q Z) : Banding q := h.pinned.banding

lemma desc (h : Knob q Z) (k : Banding r) (m : Jointly X) :
    ∃ f : Y ⟶ Z, q ≫ f = r := by
  have aux i : ∃ f : Y.obj i ⟶ Z.obj i, q.app i ≫ f = r.app i := by
    obtain ⟨e, c, he⟩ := h i
    obtain ⟨_, _, hi, _, _⟩ := m i i
    exact c.desc hi.1 ((k i).low hi.2) (by rw [r.naturality, he]; simp)
  choose f hf using aux
  refine ⟨⟨f, ?_⟩, Rep.hom_ext fun i => hf i⟩
  intro i j e
  obtain ⟨_, _, hi, hj, _⟩ := m i j
  apply (h.banding i).cancel hi.1 ((k j).low hj.2)
  rw [← Category.assoc, ← q.naturality, Category.assoc, hf, r.naturality,
    ← Category.assoc, hf]

lemma cross (h : Knob q Z) (k : Knob r Y) (m : Jointly X) :
    ∃ i : Y ≅ Z, q ≫ i.hom = r := by
  obtain ⟨f, hf⟩ := h.desc k.banding m
  obtain ⟨g, hg⟩ := k.desc h.banding m
  exact ⟨⟨f, g, h.banding.ext h.banding m (by simp [← Category.assoc, hf, hg]),
    k.banding.ext k.banding m (by simp [← Category.assoc, hf, hg])⟩, hf⟩

lemma iso (h : Knob q Z) (k : Banding r)
    (m : Jointly X fun P => ∀ i, P.Z (Y.obj i) = P.Z (Z.obj i)) :
    ∃ i : Y ≅ Z, q ≫ i.hom = r := by
  obtain ⟨f, rfl⟩ := h.desc k m.relax
  have : IsIso f := by
    apply Rep.isIso
    intro i
    obtain ⟨_, _, hi, _, e⟩ := m i i
    have hh : CuffChain (C := C.triCat) (q.app i ≫ f.app i) := k i
    exact hh.isIso hi ((h.banding i).ioc hi) (e i)
  exact ⟨asIso f, rfl⟩

end Knob

end OAI.NumberTheory.Langlands.LatticeModifications.Widen
