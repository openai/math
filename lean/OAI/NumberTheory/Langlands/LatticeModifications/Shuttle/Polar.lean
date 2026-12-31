module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Dials

/-!
# The criterion for an extending ray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Probe Functor Limits

variable {ι : Type} {d : ι → ℕ}

variable {A B : DGCat.{0}}

abbrev polar : Region ι ℚ :=
  ⟨Set.Ici 0, Set.nonempty_Ici, isUpperSet_Ici _⟩

abbrev Pole (d : ι → ℕ) := SubLine d polar.set

def Long (X : Pole d ⥤ A.Obj) : Prop :=
  ∃ Y, Nonempty ((ray d _ A).obj Y ≅ X)

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


lemma Long.post {X : Pole d ⥤ A.Obj} (h : Long X) (G : (A ⇉ B).Obj) :
    Long (X ⋙ G.h) := by
  obtain ⟨Y,⟨i⟩⟩ := h
  refine ⟨(G.post (Probe.shape ℚ d)).ob Y,?_⟩
  change Nonempty ((((G.post _).h ⋙ ray _ _ _)).obj Y ≅ _)
  rw [ray_post]
  exact ⟨isoWhiskerRight i G.h⟩

lemma Long.iso {X Y : Pole d ⥤ A.Obj} (h : Long X) (i : X ≅ Y) : Long Y :=
  let ⟨_,⟨j⟩⟩ := h; ⟨_,⟨j ≪≫ i⟩⟩

variable [Stable A] {F : (cpx (Pole d)).Obj ⥤ A.Obj}

lemma long [RegionAPI] [Finite ι] (f : Rig F)
    (k : ∀ Z, (polar.spec d).rel Z → IsZero (F.obj Z)) :
    Long (cpx.ι _ ⋙ F) := by
  obtain ⟨G,rfl⟩ := f
  let X := (polar.spec d).lift G k
  obtain ⟨Y,⟨e⟩⟩ := Region.exists_extension_lines (R := polar) X
  exact ⟨Y, ⟨e ≪≫ eqToIso ((polar.spec d).run_lift G k)⟩⟩

lemma Long.zero [MoritaLaw] {P} (l : Lens P (𝟭 A.Obj))
    (f : Rig F) (p : ∀ i, P (F.obj ((cpx.ι _).obj i)))
    (h : Long (cpx.ι _ ⋙ F)) (Z) (z : (polar.spec d).rel Z) :
    IsZero (F.obj Z) := by
  obtain ⟨Y,⟨i⟩⟩ := h
  let X := (polar.res d A).obj Y
  let G := (polar.spec d).under X
  let e : cpx.ι _ ⋙ G.h ≅ cpx.ι _ ⋙ F := eqToIso (polar.lines_res d Y) ≪≫ i
  obtain ⟨u⟩ := l.iso (cpx.control _) f (Rig.enh G) e.symm p
  exact ((polar.spec d).killed X Z z).of_iso (u.app Z)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
