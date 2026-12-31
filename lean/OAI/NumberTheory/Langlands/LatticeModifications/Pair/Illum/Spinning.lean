module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Receive
public import OAI.NumberTheory.Langlands.Probe.Show
public import OAI.NumberTheory.Langlands.BUP.Map

/-! # Receiving along a spin (assembly of probe arrows) -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Probe
variable {σ : Type} {d : σ → ℕ}

/-- Trace through line `t` of a probe light. -/
abbrev strip {C D : DGCat.{0}} (j : C ⟶ Probe.cat ℚ d D) (t : Line ℚ d) :=
  j.h ⋙ (vert D ((spec ℚ d).corner t)).h

abbrev cell {C D : DGCat.{0}} [Stable C] [Stable D]
    (j : C ⟶ Probe.cat ℚ d D) (t : Line ℚ d) :=
  acFunctor (strip j t)

open Functor

private def postCell {C D E : DGCat.{0}} (j : C ⟶ Probe.cat ℚ d D)
    (t : Line ℚ d) (F : D ⟶ E) :
    strip (j ≫ F.diag _) t ≅ strip j t ⋙ F.h :=
  isoWhiskerRight (j.hComp _) _ ≪≫ associator _ _ _ ≪≫
  isoWhiskerLeft j.h (isoWhiskerRight (postPanel d F) ((evaluation ..).obj t))

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {A : I → Ac.{0}} [∀ i, Abel (A i)] [∀ i, Measured (A i)]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
variable {D : I → DGCat.{0}} [∀ i, Stable (D i)] {L : BUP U D}

local notation "R" => U.ranked A

private def alongCell {C D E F : DGCat.{0}} {u : C ⟶ D} {v : E ⟶ F}
    {j : C ⟶ Probe.cat ℚ d E} {k : D ⟶ Probe.cat ℚ d F}
    {a : C.Obj ⥤ D.Obj} {b : E.Obj ⥤ F.Obj}
    (h : j ≫ v.diag _ = u ≫ k)
    (x : u.h ≅ a) (y : v.h ≅ b) (t : Line ℚ d) :
    strip j t ⋙ b ≅ a ⋙ strip k t :=
  isoWhiskerLeft _ y.symm ≪≫ (postCell j t v).symm ≪≫
  eqToIso (congrArg (fun x => strip x t) h) ≪≫ isoWhiskerRight (u.hComp k) _ ≪≫
  associator _ _ _ ≪≫ isoWhiskerRight x _

lemma Receives.spin [Stable K.pre] [Stable L.pre]
    {j : ∀ i, C i ⟶ Probe.cat ℚ d (D i)} {J : K.cat ⟶ Probe.cat ℚ d L.cat}
    {v : ∀ i, AF (D i).triCat.ac (A i)} {V : AF L.cat.triCat.ac (R).cat}
    (h : Receives L v V)
    (s : K.ViaD L (shape ℚ d) id j J) (t : Line ℚ d) :
    Receives K (fun i => (cell (j i) t).seq (v i)) ((cell J t).seq V) := by
  obtain ⟨p,b,a⟩ := s
  exact h.along _ _ (strip p t)
    (alongCell a (DMap.hMk _) (DMap.hMk _) _)
    (fun i => alongCell (b i) (Strict.hArr _) (Strict.hArr _) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
