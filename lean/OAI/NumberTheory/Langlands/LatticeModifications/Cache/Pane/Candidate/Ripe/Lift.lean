module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Candidate
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Preadditive
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Aisle

/-! Constructing the two panels from positive prescriptions. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Rees Limits

variable {A M J : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    {D C : DGCat.{0}}

namespace Candidate.Ripe

variable [Stable D] [MoritaLaw]

lemma seed {c : Candidate (X := A)
    (fun _ : Unit => (Row.srcF : Row M D.Obj ⥤ D.Obj))} (h : c.Ripe)
    (q : Mute c.obj) (ha : ∀ j, (c.target j).Additive) :
    ∃ a : Row M (Enh (cpx A) D), Nonempty ((a.map (atGens D)).play ≅ h.make) :=
  realize_seed h.make q inferInstance inferInstance

variable [Stable C] {r : Aisle A} {w : J → D.Obj ⥤ C.Obj}
    {c : Candidate (X := Pad r.d) (fun j => Row.mapF (M := M) (w j))}

lemma aisle (h : c.Ripe) (hr : r.Valid)
    (v : J → Enh D C) (e : (fun j => (v j).h) = w)
    (detect : ∀ u, (∀ j, IsZero ((w j).obj u)) → IsZero u)
    (q : Mute c.obj) (q' : ∀ j, Mute (fun p => (c.obj p).map (w j)))
    (ok : ∀ j, (Row.pack (c.target j)).Both r.Possible) :
    ∃ a : Row M (r.Pack D), Nonempty ((a.map (r.glance D)).play ≅ h.make) := by
  subst w
  have row a : (Pad.row _ a ⋙ h.make).Additive :=
    h.additive _ fun j => row_additive _ ((ok j).1.bi.row _) ((ok j).2.bi.row _)
  have col x : (Pad.col _ x ⋙ h.make).Additive :=
    h.additive _ fun j => row_additive _ ((ok j).1.bi.col _) ((ok j).2.bi.col _)
  have bi (π : Row M D.Obj ⥤ D.Obj) [π.Additive] : Pad.Bi (h.make ⋙ π) :=
    ⟨fun a => by rw [← Functor.assoc]; infer_instance,
      fun x => by rw [← Functor.assoc]; infer_instance⟩
  apply row_realize hr.quietFF h.make q
  constructor
  · refine hr.of_detect (bi Row.srcF) (fun p p' => (q p p').1.1) v detect
      (fun j p p' => (q' j p p').1.1) (fun j => ?_)
    exact (ok j).1.of_iso (Functor.isoWhiskerRight (h.iso j).symm Row.srcF)
  · refine hr.of_detect (bi Row.tgtF) (fun p p' => (q p p').2.2) v detect
      (fun j p p' => (q' j p p').2.2) (fun j => ?_)
    exact (ok j).2.of_iso (Functor.isoWhiskerRight (h.iso j).symm Row.tgtF)

end Candidate.Ripe

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
