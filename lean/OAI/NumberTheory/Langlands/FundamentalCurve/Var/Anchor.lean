module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Spool
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Localized formulas
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

lemma tote.push {X Y Z : N} (e : IsoA (X ⊗ₒ Y) Z)
    (v : Sb Y) (u : Sb (X ⊗ₒ E)) (f : Mor E F) :
    (Z ◁ₐ f).push (tote e v u) = tote e v ((X ◁ₐ f).push u) := by
  rw [tote,tote, Rule.tensor_push_r, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun g => Mor.push g _)
  unfold leanRight
  strings

lemma wing_square {X : N} (u v : Sb (X ⊗ₒ E)) (a b : Sb F) :
    wing (u ⊓ v) (a ⊓ b) = wing u a ⊓ wing v b := by
  rw [wing,Spool.box_inf,(tAssoc ..).hom_monic.push_inf]; rfl

namespace Arc

variable (D) in
def passive (m : Machine D.P) (a : Sb E) : Rule m E := fun n _ => (D.S.rel n).tensor a

variable (D) in
/-- Extra pins on anchors not in the interface: joint
= cylinder intersect new scene. -/
structure Anchored (T : Rule m E) : Prop where
  formula : D.Formula T
  extra {n : Machine D.P} (i : m.Emb n) (c : Loom D.P n.A) :
    (∀ j t a, (c.lab j).hook t ≠ i.a a) →
    T _ (i.trans (.take n c)) =
      (D.S.rel _).tensor ⊤ ⊓ tote (n.onTake c) ⊤ (T _ i)

namespace Anchored
variable {T U : Rule m E}

lemma inf (t : D.Anchored T) (u : D.Anchored U) : D.Anchored (T ⊓ U) where
  formula := t.formula.inf u.formula
  extra i c h := by
    rw [Pi.inf_apply, Pi.inf_apply, t.extra i c h, u.extra i c h, Pi.inf_apply, Pi.inf_apply]
    rw [← inf_inf_distrib_left]
    unfold tote
    rw [← (leanRight ..).hom_monic.push_inf, ← Spool.box_inf, inf_idem]

lemma amplify (t : D.Anchored T) (a : Sb F) : D.Anchored (T.amplify a) where
  formula := t.formula.amplify _
  extra i c h := by
    rw [Rule.amplify,Rule.amplify,t.extra i c h,tote.wing_eq]
    convert wing_square _ _ ⊤ a using 2
    · rw [top_inf_eq]
    · rw [wing,Sb.assoc_push_tensor,Sb.top_tensor_top]

lemma turn (t : D.Anchored T) (e : IsoA E F) :
    D.Anchored (Rule.push e.hom T) where
  formula := t.formula.push _
  extra i c h := by
    rw [Rule.push,Rule.push,t.extra i c h]
    erw [((IsoA.refl _).tensor e).hom_monic.push_inf,tote.push,
      Sb.push_tensor,Mor.aid_push,Mor.push_top,e.hom_epic.range]

lemma mark (a : m.A.pos) : D.Anchored (Rule.mark D.B m a) where
  formula := .mark D.badge m a
  extra _ c h := D.badge.meet _ c _ (fun j t => h j t a)

lemma full (m : Machine D.P) (E) : D.Anchored (Rule.full D.S m E) where
  formula := .full D.scene ..
  extra i c _ :=
    (inf_eq_left.mpr ((Rule.Structural.full D.scene m E).take i c)).symm

lemma passive (m : Machine D.P) (a : Sb E) : D.Anchored (D.passive m a) := by
  have e : D.passive m a = Rule.push a.incl (Rule.full D.S m _) := by
    funext n i
    rw [Rule.push,Rule.full,Sb.push_tensor,Mor.aid_push,Mor.push_top,Sb.range_incl]
    rfl
  refine ⟨by rw [e]; exact (full ..).formula.push _, ?_⟩
  intro n i c h
  have le : D.S.rel (n.take c) ≤ (n.onTake c).hom.push ((D.S.rel n).tensor ⊤) := by
    rw [(n.onTake c).push_eq_pull, ← Mor.push_le_iff]
    exact D.scene.le ..
  rw [Arc.passive, Arc.passive, tote.tensor_eq, ← Spool.box_inf, inf_eq_left.mpr le, top_inf_eq]

end Anchored
end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
