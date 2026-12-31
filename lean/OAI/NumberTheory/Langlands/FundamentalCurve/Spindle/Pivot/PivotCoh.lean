module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot.PivotOps
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Coherence of pivots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
namespace Pivot
variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {X Y Z : I → C} {A B E : D}
variable (p : Pivot h X A) (q : Pivot h Y B) (r : Pivot h Z E)

private lemma square {f : ∀ i, Mor (X i) (Y i)} {g : Mor A B}
    (e : h.g.map (p.tie q f) ≫ₐ q.e.hom = p.e.hom ≫ₐ g) : p.map q f = g := by
  rw [map_eq,e,IsoA.inv_hom_seq]

def unit (h : Hub U C D) : Pivot h (fun _ => tUnit C) (tUnit D) :=
  ofIso (tUnit (pathPlan U C).Seq) h.g.unit.symm

lemma assoc :
    ((p.tensor q).tensor r).map (p.tensor (q.tensor r)) (fun _ => (tAssoc _ _ _).hom) =
      (tAssoc _ _ _).hom := by
  apply square
  change
    h.g.map (tAssoc p.path q.path r.path).hom ≫ₐ (h.g.mul ..).inv ≫ₐ
      (p.e.hom ⊗ₐ ((h.g.mul ..).inv ≫ₐ (q.e.hom ⊗ₐ r.e.hom))) =
    ((h.g.mul ..).inv ≫ₐ (((h.g.mul ..).inv ≫ₐ (p.e.hom ⊗ₐ q.e.hom)) ⊗ₐ r.e.hom)) ≫ₐ _
  strings [h.g]

lemma braid : (p.tensor q).map (q.tensor p) (fun _ => (tBraid _ _).hom) =
    (tBraid _ _).hom := by
  apply square
  change h.g.map (tBraid p.path q.path).hom ≫ₐ (h.g.mul ..).inv ≫ₐ (q.e.hom ⊗ₐ p.e.hom) =
    ((h.g.mul ..).inv ≫ₐ (p.e.hom ⊗ₐ q.e.hom)) ≫ₐ _
  strings [h.g]

lemma lunit : ((unit h).tensor p).map p (fun _ => (tLUnit _).hom) = (tLUnit _).hom := by
  apply square
  change h.g.map (tLUnit p.path).hom ≫ₐ p.e.hom =
    ((h.g.mul ..).inv ≫ₐ (h.g.unit.inv ⊗ₐ p.e.hom)) ≫ₐ _
  strings [h.g]

lemma runit : (p.tensor (unit h)).map p (fun _ => (tRUnit _).hom) = (tRUnit _).hom := by
  apply square
  change h.g.map (tRUnit p.path).hom ≫ₐ p.e.hom =
    ((h.g.mul ..).inv ≫ₐ (p.e.hom ⊗ₐ h.g.unit.inv)) ≫ₐ _
  strings [h.g]

lemma map_inv (f : ∀ i, IsoA (X i) (Y i)) (g : IsoA A B)
    (k : p.map q (fun i => (f i).hom) = g.hom) :
    q.map p (fun i => (f i).inv) = g.inv := by
  rw [← Mor.aid_seq (q.map ..), ← g.inv_hom, Mor.seq_assoc,
    ← k, map_seq]
  simp only [IsoA.hom_inv,map_aid,Mor.seq_aid]

def fold : (s : Shape) → Pivot h (fun i => s.eval (fun _ => X i)) (s.eval (fun _ => A))
  | .one => unit h
  | .leaf => p
  | .pair l r => (fold l).tensor (fold r)

abbrev eval (u : Ctx Unit) :
    Pivot h (fun i => u.eval (fun _ => X i)) (u.eval (fun _ => A)) :=
  p.fold u.shape

lemma eval_pair (u v) : p.eval (u.pair v) = (p.eval u).tensor (p.eval v) := rfl

open Ctx Ctx.Iso

lemma map_coh {u v : Ctx Unit} (e : Iso u v) :
    (p.eval u).map (p.eval v) (fun i => (e.coh (fun _ => X i)).hom) =
      (e.coh (fun _ => A)).hom := by
  induction e using Iso.induction with
  | refl => simp only [coh_refl,IsoA.refl_hom,map_aid]
  | symm _ ih =>
    simp only [coh_symm,IsoA.symm_hom]
    exact map_inv _ _ _ _ ih
  | trans _ _ ih jh =>
    simp only [coh_trans,IsoA.trans_hom]
    rw [← ih,← jh,map_seq]
  | pair _ _ ih jh =>
    simp only [coh_pair,IsoA.tensor,eval_pair]
    rw [← ih,← jh,← map_tensor]
  | assoc =>
    simp only [coh_assoc,eval_pair]
    exact assoc _ _ _
  | braid =>
    simp only [coh_braid,eval_pair]
    exact braid _ _
  | lunit =>
    simp only [coh_lunit,eval_pair]
    exact lunit _
  | runit =>
    simp only [coh_runit,eval_pair]
    exact runit _

lemma word_eval (w : Tree) : p.word w = p.eval w.ctx := by
  induction w with
  | leaf => rfl
  | pair l r ih jh =>
    rw [word,ih,jh]; rfl

lemma map_reindex {w v : Tree} (e : w.pos ≃ v.pos) :
    (p.word w).map (p.word v) (fun i => (Tree.reindex e (X i)).hom) =
      (Tree.reindex e A).hom := by
  rw [word_eval,word_eval]
  exact p.map_coh (Tree.ctxIso e)

end Pivot

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
