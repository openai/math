module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rare.SweepRarity
public import OAI.NumberTheory.Langlands.Price.Scripts
public import OAI.NumberTheory.Langlands.DG.Cpx
import OAI.NumberTheory.Langlands.DG.TwHull

/-!
# Rare by script generation
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rare

open DG _root_.CategoryTheory UpperHalfPlane

variable {X : Dial} {ι : Type} {test : ι → X.C.Obj}

lemma stable : X.C.triCat.Stable (Rare test) where
  zero := of_isZero (Limits.isZero_zero _)
  left t := (tri t).2.1
  mid t := (tri t).1
  right t := (tri t).2.2

lemma scripts {R : DGCat.{0}} [Stable R] {j : Enh R X.C}
    (P : Price X.C.triCat) (eq : P = X.price I)
    (whole : seq.Presents (P.Pres j) j) (dc : P.DirectComplete)
    (r : ∀ a, Rare test (j.ob a))
    (v : X.C.Obj) : Rare test v := by
  subst P
  obtain ⟨c,-,es⟩ := whole.cone
  obtain ⟨u,⟨e⟩⟩ := es.1 v
  have src : (X.price I).SRC (atV c.u u) :=
    (Price.StrongSeq.src_iff u.property dc).mpr (c.colim u)
  intro _ h
  exact iso (apex src (fun _ => r _)) e h

lemma cells {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A] {j : Enh (cpx A) X.C}
    (r : ∀ a, Rare test (j.ob ((cpx.ι A).obj a))) (u : (cpx A).Obj) : Rare test (j.ob u) :=
  tw.stable_of_terms (stable.comap j.exact) u (fun _ => r _)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Rare
