module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Slate

/-!
# Aperture slides
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


namespace Photo

variable [Serre.Available.{0}]

structure Slide (x u : Photo f U m) : Prop where
  box : x.box = u.box
  width : x.w = u.w

abbrev uncover (x : Photo f U m) : Photo f U m :=
  ⟨x.toSlate,x.w,x.full,aid _,(IsoA.refl _).hom_monic⟩

variable {x u : Photo f U m}

lemma Slide.slate (c : Slide x u) : x.toSlate = u.toSlate := by
  rcases x with ⟨⟨a,_⟩,_⟩
  rcases u with ⟨⟨b,_⟩,_⟩
  have h : a = b := c.box
  subst b; rfl

/-- Definitionally `x.ι` if slates definitionally agree. -/
def Slide.entry (c : Slide x u) : Mor x.wire u.full :=
  c.slate ▸ x.ι

lemma Slide.monic (c : Slide x u) : c.entry.Monic := by
  rcases x with ⟨a,_⟩
  rcases u with ⟨b,_⟩
  have h : a = b := c.slate
  subst b
  assumption

lemma Slide.iso (c : Slide x u) (h : x.ι.IsIso) : c.entry.IsIso := by
  rcases x with ⟨a,_⟩
  rcases u with ⟨b,_⟩
  have h : a = b := c.slate
  subst b
  assumption

variable {Z : Type} (r : Recipe U (f.lamp m) Z)

lemma Slide.openLeft (c : Slide x u) (y : Photo f U m) (z : Z) :
    x.kernel y r z = (c.entry ⊗ₐ aid _).pull (u.uncover.kernel y r z) := by
  rw [kernel,kernel,← Mor.seq_pull,tMap_seq_tMap,c.width]
  rcases x with ⟨a,_,_,_,_⟩
  rcases u with ⟨b,_,_,_,_⟩
  have h : a = b := c.slate
  subst b
  simp [uncover, Slide.entry]

lemma Slide.openRight (c : Slide x u) (y : Photo f U m) (z : Z) :
    y.kernel x r z = (aid _ ⊗ₐ c.entry).pull (y.kernel u.uncover r z) := by
  rw [kernel,kernel,← Mor.seq_pull,tMap_seq_tMap,c.width]
  rcases x with ⟨a,_,_,_,_⟩
  rcases u with ⟨b,_,_,_,_⟩
  have h : a = b := c.slate
  subst b
  simp [uncover, Slide.entry]

end Photo

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
