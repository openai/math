module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Censors
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Animator
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Ears

/-!
# Two consequences of sharp families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]
-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

open Month Functor Probe

variable {J : Type} {e : J → Test A B} {stock : Entries A → Prop}
variable [RoofLaw]

lemma censors (h : Sharp U e stock) (p : ∀ j, Paid U (e j)) :
    ∃ t : Censors (harbor U A) (harbor U B) J,
      t.look = (fun j => (actor U (e j)).h) ∧
      ∀ X, stock X → t.tested (skiff U X) := by
  obtain ⟨v⟩ := h.detect p
  refine ⟨⟨v.hears,_,v.stable,fun _ => Rig.enh _,fun j => link_follows.pays (p j),?_⟩,
    rfl,v.sees⟩
  intro X x y gone
  refine v.gone X x y (fun j => ⟨(follows_runTest.pays (p j)).bulk x,
    (gone j).2.congr' ?_⟩)
  filter_upwards [link_follows (e := e j) X] with i w
  exact (price _).mass_iso w.some

omit [Db.Law] [RoofLaw] in
lemma viaIso {C D : Type} [Category.{0} C] [Category.{0} D]
    {F G : C ⥤ D} (e : F ≅ G) {X Y} (f : X ⟶ Y) (h : IsIso (G.map f)) :
    IsIso (F.map f) := by

  exact IsIso.of_isIso_fac_right (e.hom.naturality f)

lemma Sharp.iso (h : Sharp U e stock) (p : ∀ j, Paid U (e j))
    {X Y : Month U A} (f : X ⟶ Y) (x : Light X) (y : Light Y)
    (a : stock X.val) (b : stock Y.val)
    (seen : ∀ j, IsIso ((read (e j) ⋙ night U B).map f)) :
    IsIso ((night U A).map f) := by
  let s := harbor U A
  let t := harbor U B
  obtain ⟨c,u,v⟩ := censors h p
  obtain ⟨Z,g,w⟩ := s.germ.triCat.cone ((seed U A).map f)
  refine (s.sail.exact w).iso₁_iff.mpr (s.verdier.isZero_iff.mpr (c.detect Z
    (s.bulk_stable.right w.ext x.foam.bulk y.foam.bulk)
    (c.stable.right w.ext (v _ a) (v _ b)) ?_))
  intro j
  rw [u]
  exact t.verdier.isZero_iff.mp
    ((t.sail.exact ((actor U (e j)).exact w)).iso₁_iff.mp
      (viaIso (isoWhiskerRight (masks (p j)) t.sail.h) f (seen j)))

variable [BUP.Law] [U.CI] {ι : Type} {d : ι → ℕ}

lemma Sharp.long [RegionAPI] [Finite ι] (h : Sharp U e stock) (p : ∀ j, Paid U (e j))
    (X : Pole d ⥤ Month U A) [X.Additive]
    (light : ∀ i, Light (X.obj i)) (s : ∀ i, stock (X.obj i).val)
    (seen : ∀ j, Long (X ⋙ read (e j) ⋙ night U B)) :
    Long (X ⋙ night U A) := by
  obtain ⟨c,u,v⟩ := censors h p
  refine c.long (X ⋙ seed U A) (fun i => (light i).foam) (fun i => v _ (s i)) ?_
  intro j
  rw [u]
  exact (seen j).iso (isoWhiskerLeft X
    (isoWhiskerRight (masks (p j)).symm (harbor U B).sail.h))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
