module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeMV
public import Mathlib.Order.CompleteBooleanAlgebra

/-! # Descent for finite open covers -/

@[expose] public section
noncomputable section
open CategoryTheory Opposite
namespace OAI.NumberTheory.Transcendence.Cube

universe u

variable {ι : Type} {L : Type*} [Order.Frame L]

/-- Cube of finite intersections. -/
def opens (U : ι → L) : Cube ι ⥤ L where
  obj a := ⨅ i ∈ a.unop, U i
  map f := homOfLE <| le_iInf₂ fun i hi ↦ iInf₂_le i (subset f hi)

variable (U : ι → L)

lemma opens_obj (a : Cube ι) : (opens U).obj a = ⨅ i ∈ a.unop, U i := rfl
@[simp] lemma opens_empty : (opens U).obj empty = ⊤ := by simp [opens_obj]
@[simp] lemma opens_one (i : ι) : (opens U).obj (one i) = U i := by simp [opens_obj]

lemma opens_cartesian : IsCartesian (opens U) := by
  intro a b c d ab ac bd cd h _
  refine IsPullback.mk' (Subsingleton.elim ..) (fun _ _ _ _ _ ↦ Subsingleton.elim ..) ?_
  intro x f g _
  refine ⟨homOfLE (le_iInf₂ fun i hi ↦ ?_), Subsingleton.elim .., Subsingleton.elim ..⟩
  rcases h i hi with hb | hc
  · exact (leOfHom f).trans (iInf₂_le i hb)
  · exact (leOfHom g).trans (iInf₂_le i hc)

variable (P : Lᵒᵖ ⥤ Cx.{u})
open Cx

def BinaryMV : Prop := ∀ X Y : L,
  IsCart
    (P.map (homOfLE (show X ≤ X ⊔ Y from le_sup_left)).op)
    (P.map (homOfLE le_sup_right).op)
    (P.map (homOfLE inf_le_left).op)
    (P.map (homOfLE inf_le_right).op)

lemma BinaryMV.square {P : Lᵒᵖ ⥤ Cx.{u}} (h : BinaryMV P)
    {X Y Z W : L}
    (xy : Y ⟶ X) (xz : Z ⟶ X) (yw : W ⟶ Y) (zw : W ⟶ Z)
    (hx : X = Y ⊔ Z) (hw : W = Y ⊓ Z) :
    IsCart (P.map xy.op) (P.map xz.op) (P.map yw.op) (P.map zw.op) := by
  subst X W; exact h Y Z

private def inter (V : L) : Cube ι ⥤ L where
  obj a := V ⊓ (opens U).obj a
  map f := homOfLE (inf_le_inf le_rfl (leOfHom ((opens U).map f)))

private def shrink {V W : L} (h : W ≤ V) :
    (inter U V).op ⋙ P ⟶ (inter U W).op ⋙ P :=
  Functor.whiskerRight (NatTrans.op (show inter U W ⟶ inter U V from ⟨fun _ ↦ homOfLE (inf_le_inf h le_rfl),
    fun _ _ _ ↦ Subsingleton.elim ..⟩)) P

variable [LinearOrder ι] [Fintype ι]

private def ok (V : L) := ((baseCell ι).coh ((inter U V).op ⋙ P)).Acyclic

private lemma ok_one {V : L} (i : ι) (h : V ≤ U i) : ok U P V := by
  refine acyclic_axis _ i ?_
  intro a
  have k : IsIso ((inter U V).map ((hinge i).app a)) := by
    refine ⟨homOfLE ?_, Subsingleton.elim .., Subsingleton.elim ..⟩
    refine le_inf inf_le_left (le_iInf₂ fun j hj ↦ ?_)
    rcases (Finset.mem_cons (h := lower_missing a)).mp hj with rfl|hj
    · exact inf_le_left.trans h
    · exact inf_le_right.trans (iInf₂_le j hj)
  exact iso_qiso (asIso (P.map ((inter U V).map ((hinge i).app a)).op))

private lemma ok_sup (hmv : BinaryMV P) {V W : L} (hv : ok U P V)
    (hw : ok U P W) (hi : ok U P (V ⊓ W)) : ok U P (V ⊔ W) := by
  refine acyclic_mv (shrink _ _ le_sup_left) (shrink _ _ le_sup_right)
    (shrink _ _ inf_le_left) (shrink _ _ inf_le_right) ?_ hv hw hi
  rintro ⟨a⟩
  apply hmv.square
  · exact inf_sup_right ..
  · simpa [inter] using inf_inf_inf_comm V W ((opens U).obj a) ((opens U).obj a)

/-- Finite open-cover descent for any MV cohomology.
The augmentation from the punctured cube thus induces a quasi-isomorphism
(`qiso_pull_augBase`). -/
lemma acyclic_opens (cover : (⨆ i, U i) = (⊤ : L))
    (mv : BinaryMV P) (empty : (P.obj (op ⊥)).Acyclic) :
    ((baseCell ι).coh ((opens U).op ⋙ P)).Acyclic := by
  have htop : inter U ⊤ = opens U := by
    refine CategoryTheory.Functor.ext (fun _ ↦ top_inf_eq _) ?_
    intros; exact Subsingleton.elim ..
  rw [← htop]
  change ok U P ⊤
  have good (s : Finset ι) : ok U P (⨆ i ∈ s, U i) := by
    induction s using Finset.induction_on with
    | empty =>
      apply acyclic_terms
      rintro ⟨a⟩
      simpa [inter] using empty
    | @insert i s hi ih =>
      rw [Finset.iSup_insert]
      exact ok_sup U P mv (ok_one U P i le_rfl) ih (ok_one U P i inf_le_left)
  simpa [cover] using good Finset.univ

end OAI.NumberTheory.Transcendence.Cube
