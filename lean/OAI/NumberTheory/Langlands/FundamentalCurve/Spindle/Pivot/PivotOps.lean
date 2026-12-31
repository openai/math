module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Pivot
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Pivot operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Filter Topology

namespace Pivot

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {X Y Z : I → C} {A B E : D}
variable (p : Pivot h X A) (q : Pivot h Y B) (r : Pivot h Z E)

lemma map_inl : p.map (p.plus q) (fun _ => bip.inl) = bip.inl := by
  change p.e.inv ≫ₐ h.g.map bip.inl ≫ₐ (h.g.bipIso ..).hom ≫ₐ
      bip.map p.e.hom q.e.hom = _
  rw [AF.bipIso_inl_hom_seq, bip.inl_map, IsoA.inv_hom_seq]

lemma map_fst : (p.plus q).map p (fun _ => bip.fst) = bip.fst := by
  change (bip.map p.e.inv q.e.inv ≫ₐ (h.g.bipIso ..).inv) ≫ₐ
      h.g.map bip.fst ≫ₐ p.e.hom = _
  rw [Mor.seq_assoc, AF.bipIso_inv_fst_seq,
    ← Mor.seq_assoc, bip.map_fst, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma map_inr : q.map (p.plus q) (fun _ => bip.inr) = bip.inr := by
  change q.e.inv ≫ₐ h.g.map bip.inr ≫ₐ (h.g.bipIso ..).hom ≫ₐ
      bip.map p.e.hom q.e.hom = _
  rw [AF.bipIso_inr_hom_seq, bip.inr_map, IsoA.inv_hom_seq]

lemma map_snd : (p.plus q).map q (fun _ => bip.snd) = bip.snd := by
  change (bip.map p.e.inv q.e.inv ≫ₐ (h.g.bipIso ..).inv) ≫ₐ
      h.g.map bip.snd ≫ₐ q.e.hom = _
  rw [Mor.seq_assoc, AF.bipIso_inv_snd_seq,
    ← Mor.seq_assoc, bip.map_snd, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

lemma cut_prod (u : ∀ i, Sb (X i)) (v : ∀ i, Sb (Y i)) :
    (p.plus q).cut (fun i => (u i).prod (v i)) = (p.cut u).prod (q.cut v) := by
  unfold Sb.prod
  rw [cut_inf, cut_pull _ p, cut_pull _ q, map_fst, map_snd]

lemma cut_range (f : ∀ i, Mor (X i) (Y i)) :
    q.cut (fun i => (f i).range) = (p.map q f).range := by
  simp only [← Mor.push_top]
  rw [cut_push p, cut_top]

lemma map_tensor {Z' : I → C} {E' : D} (s : Pivot h Z' E')
    (f : ∀ i, Mor (X i) (Z i)) (g : ∀ i, Mor (Y i) (Z' i)) :
    (p.tensor q).map (r.tensor s) (fun i => f i ⊗ₐ g i) =
      p.map r f ⊗ₐ q.map s g := by
  rw [map_eq p, map_eq q]
  change (p.e.inv ⊗ₐ q.e.inv ≫ₐ (h.g.mul ..).hom) ≫ₐ
      h.g.map (p.tie r f ⊗ₐ q.tie s g) ≫ₐ (h.g.mul ..).inv ≫ₐ r.e.hom ⊗ₐ s.e.hom = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc (h.g.mul ..).hom, ← h.g.mul_nat,
    Mor.seq_assoc, IsoA.hom_inv_seq, tMap_seq_tMap, tMap_seq_tMap]

lemma tape_tensor (u : ∀ i, Sb (X i)) (v : ∀ i, Sb (Y i)) :
    (p.tensor q).tape (fun i => (u i).tensor (v i)) =
      (p.tape u).tensor (q.tape v) := by
  apply (pathPlan U C).seq_sb_ext
  intro i
  rw [eval_tape]
  change _ = ((pathPlan U C).evalT i).sub ((p.tape u).tensor (q.tape v))
  rw [STFun.sub_tensor _ ((pathPlan U C).eval_exact i).rightExact]
  change _ = (aid _).push ((((pathPlan U C).eval i).sub (p.tape u)).tensor
    (((pathPlan U C).eval i).sub (q.tape v)))
  rw [Mor.aid_push, eval_tape, eval_tape]

lemma cut_tensor [TensorRightExact D] (u : ∀ i, Sb (X i)) (v : ∀ i, Sb (Y i)) :
    (p.tensor q).cut (fun i => (u i).tensor (v i)) =
      (p.cut u).tensor (q.cut v) := by
  rw [cut_eq, cut_eq, cut_eq, tape_tensor, STFun.sub_tensor _ h.exact.rightExact]
  change (((h.g.mul ..).inv ≫ₐ p.e.hom ⊗ₐ q.e.hom)).push _ = _
  rw [← Mor.seq_push, IsoA.hom_inv_seq, Sb.push_tensor]

lemma map_col_inc (c : Col) (k : c.pos) :
    p.map (p.col c) (fun i => (c.pack (X i)).inc k) = (c.pack A).inc k := by
  induction c with
  | zero => exact Empty.elim k
  | one => exact p.map_aid
  | plus c d ih jh =>
    cases k with
    | inl k =>
      change p.map ((p.col c).plus (p.col d)) (fun i => (c.pack (X i)).inc k ≫ₐ bip.inl) =
        (c.pack A).inc k ≫ₐ bip.inl
      rw [← map_seq p (p.col c), map_inl, ih]
    | inr k =>
      change p.map ((p.col c).plus (p.col d)) (fun i => (d.pack (X i)).inc k ≫ₐ bip.inr) =
        (d.pack A).inc k ≫ₐ bip.inr
      rw [← map_seq p (p.col d), map_inr, jh]

lemma map_col_proj (c : Col) (k : c.pos) :
    (p.col c).map p (fun i => (c.pack (X i)).proj k) = (c.pack A).proj k := by
  apply (c.pack A).ext_out
  intro j
  by_cases e : j = k
  · subst j
    rw [Pack.diag, ← map_col_inc p, map_seq]
    simp only [Pack.diag, map_aid]
  · rw [(c.pack A).off e, ← map_col_inc p, map_seq]
    simp only [Pack.off _ e, map_zero]

lemma map_col_map (c : Col) (f : ∀ i, Mor (X i) (Y i)) :
    (p.col c).map (q.col c) (fun i => c.map (f i)) = c.map (p.map q f) := by
  apply (c.pack A).ext_out
  intro j
  rw [Col.map, Pack.inc_map, ← map_col_inc p, map_seq, ← map_col_inc q, map_seq]
  simp only [Col.map, Pack.inc_map]

end Pivot

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
