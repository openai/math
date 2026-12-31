module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Twill
public import OAI.NumberTheory.Langlands.AG.Top
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicNormal
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
import OAI.NumberTheory.Langlands.AG.Literal
import OAI.NumberTheory.Langlands.AG.QC.TensorIso

/-!
# Twill: strand splitting and tint where residue has trivial class
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) [Finite E]
open Space BK

variable {X : Space k}

abbrev white (Y : Space k) := cl (QC.Line.one Y).bund

lemma pull_white {Y : Space k} (f : X ⟶ Y) : pull f (white k Y) = white k X :=
  pull_cl ..

lemma pull_plain {M : Bund (pt k)} (h : M.obj.HasRank n) :
    pull (toPt X) (cl M) = n • white k X := by
  let Y := pt k
  have r (_ : Fin n) : (QC.Line.one Y).sheaf.HasRank 1 := (QC.Line.one Y).isLine
  have rc := QC.HasRank.qsum_of_family r
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at rc
  obtain ⟨e⟩ := qcIsoPt h rc
  rw [show cl M = _ from BK.iso (N := ⟨_,rc.isBundle⟩) e, QC.cl_qsum_of_family r, map_sum]
  change ∑ _ : Fin n, pull _ (white k Y) = _
  simp [pull_white]

lemma plain_of_free {M : Bund X} (e : M.obj ≅ QC.free X (Fin n)) :
    cl M = n • white k X := by
  let h := QC.free_fin_hasRank (pt k) n
  rw [← pull_plain k (M := ⟨_,h.isBundle⟩) h, pull_cl]
  exact BK.iso e

open chain.panel

variable (f : X ⟶ a.tile p k)

def IsPale : Prop :=
  ∀ e, pull (f ≫ a.tileBase p k) (cl (latSpace.residue p k n e)) = n • white k X

omit [Finite E] in
lemma fixed_pale {z : pt k ⟶ latSpace p k n E} (h : f ≫ a.tileBase p k = toPt _ ≫ z) :
    a.IsPale p k f := by
  intro e
  rw [h, pull_comp, pull_cl]
  exact pull_plain k ((latSpace.hasRank_red ..).pull _)

abbrev upper (i : Fin w.length) :=
  pull ((f ≫ a.tileChain p k) ≫ chain.edge p k w i) (cl (top ..))

abbrev under (i : Fin w.length) :=
  pull ((f ≫ a.tileChain p k) ≫ chain.edge p k w i) (cl (bottom ..))

lemma twill_add (h : a.IsPale p k f) (i : Fin w.length) :
    a.upper p k f i + a.under p k f i = n • white k X := by
  rw [upper, under, ← map_add, pull_comp, chain.edge_red, ← pull_comp]
  exact h _

def gleam (i : Fin w.length) : QC.Line X :=
  (if hd : (w.get i).down then
    (⟨quotient .., by
      have H := quotient_rank p k (w.get i)
      rw [Step.grRank, ite_eq_left hd, a.rank] at H
      exact H⟩ :
      QC.Line (chain p k [w.get i]))
  else
    ⟨chain.panel.floor .., by
      have : n - (n - 1) = 1 := by have := a.two_le; omega
      have H := floor_rank p k (w.get i)
      rw [Step.grRank, ite_eq_right hd, a.rank, this] at H
      exact H⟩).pull
    ((f ≫ a.tileChain p k) ≫ chain.edge p k w i)

lemma gleam_cl (i : Fin w.length) :
    cl (a.gleam p k f i).bund =
      if (w.get i).down then a.upper p k f i else a.under p k f i := by
  rw [upper, under, pull_cl, pull_cl, gleam]
  split <;> rfl

def glimmer (i : Fin w.length) (r : Bool) : QC.Line X :=
  if r then a.gleam p k f i else QC.Line.one X

lemma strand_splits [Grass.API] (h : a.IsPale p k f) (b : a.Block) (i : b.val.Edge) :
    pull f (pull (a.thread p k) (cl (a.strand _ b i))) =
      ∑ r, b.val.mult i r • cl (a.glimmer p k f (b.val.edge i) r).bund := by
  classical
  by_cases e : (b.val.step i).factor = b.val.factor
  · rw [twill_cost p k a b i e, ← pull_comp, ← Category.assoc, Fintype.sum_bool]
    have H := (a.twill_add p k f h (b.val.edge i)).symm
    unfold white at H
    rw [Polygon.mult, ite_eq_left e, Polygon.mult, ite_eq_left e, Polygon.step]
    cases hf : b.val.forward <;> cases hd : (w.get (b.val.edge i)).down <;>
      simp only [glimmer, ↓reduceIte, Bool.false_eq_true, Step.rev_down, hd,
        Bool.not_false, Bool.not_true, gleam_cl, one_smul, neg_smul, zero_smul, add_zero,
        natCast_zsmul, H]
    all_goals first | rfl | rw [← add_assoc, neg_add_cancel, zero_add] |
      rw [add_comm (a.upper ..), ← add_assoc, neg_add_cancel, zero_add]
  · have h0 : cl (a.strand (latSpace.red p k n) b i) = 0 := by
      apply BK.zero
      have hn := a.hasRank_strand (latSpace.red p k n) b i
      rw [Polygon.wt, ite_eq_right e] at hn
      exact fun _ x => (hn x).subsingleton
    rw [h0, map_zero, map_zero]
    exact (Finset.sum_eq_zero (fun r _ => by rw [Polygon.mult, ite_eq_right e, zero_smul])).symm

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

def lowC : BK X →+ A X :=
  BK.lift (fun M => chern M.obj 1) {
    iso {M _} e := chern_iso M.property e 1
    seq {M N P f g} h := by
      rw [chern_ses M.property N.property P.property f g
        (fun _ x => ⟨(h x).inj,(h x).exact,(h x).surj⟩)]
      simp [Finset.Nat.antidiagonal_succ, chern_zero M.property, chern_zero P.property,
        add_comm]
  }

lemma lowC_cl (M : Bund X) : lowC k (cl M) = chern M.obj 1 := BK.lift_cl ..

lemma lowC_pull (M : Bund X) {Y : Space k} (g : Y ⟶ X) :
    lowC k (pull g (cl M)) = A.pull g (chern M.obj 1) := by
  rw [pull_cl, lowC_cl]
  exact chern_pull M.property _ _

lemma c1_blank : c1 (QC.Line.one X) = 0 := by
  have e := (c1_mul (QC.Line.one X) (QC.Line.one X)).symm.trans
    (c1_iso (M := QC.Line.one X) (QC.tensorLid _))
  exact add_left_cancel (e.trans (add_zero _).symm)

lemma lowC_white : lowC k (white k X) = 0 :=
  (lowC_cl k _).trans (c1_blank k)

lemma gleam_tint (h : a.IsPale p k f) (i : Fin w.length) :
    c1 (a.gleam p k f i) = a.tint p k f i := by
  have e : lowC k (a.upper p k f i) =
      A.pull (f ≫ a.tileChain p k) (chain.H p k w i) := by
    rw [upper, lowC_pull, chain.H, ← A.pull_comp]
  refine (lowC_cl k (a.gleam p k f i).bund).symm.trans ?_
  rw [gleam_cl, tint]
  split
  · exact e
  · rw [map_neg, ← e, eq_neg_iff_add_eq_zero, add_comm, ← map_add, twill_add p k a f h,
      map_nsmul, lowC_white, smul_zero]

lemma strand_tint [Grass.API] (h : a.IsPale p k f) (b : a.Block) (i : b.val.Edge)
    (he : (b.val.step i).factor = b.val.factor) :
    A.pull (f ≫ a.thread p k) (chern (a.strand _ b i).obj 1) =
      if (b.val.step i).down then a.tint p k f (b.val.edge i)
      else -a.tint p k f (b.val.edge i) := by
  classical
  have e := a.gleam_tint p k f h (b.val.edge i)
  rw [← lowC_pull, pull_comp, strand_splits p k a f h, Fintype.sum_bool, map_add,
    map_zsmul, map_zsmul, glimmer, glimmer, ite_eq_left rfl, ite_eq_right (by decide),
    show lowC k (cl (QC.Line.one X).bund) = 0 from lowC_white k,
    smul_zero, add_zero, lowC_cl, ← e, Polygon.mult, ite_eq_left he]
  split <;> simp <;> rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
