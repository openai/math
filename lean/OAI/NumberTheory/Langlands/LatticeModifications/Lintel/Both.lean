module

public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.IsoAbove

import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Transport across the isomorphism open
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space

variable {k : Type} [Field k] {X Y Z U V : Space k}

structure Both (f : X ⟶ Y) (s : Set Y.Pt) (i : U ⟶ X) : Prop where
  iso : IsoAbove f s
  right : OpenImm (i ≫ f)
  range : Set.range (ptMap (i ≫ f)) = s

namespace Both

open Langlands

variable {f : X ⟶ Y} {s : Set Y.Pt} {i : U ⟶ X}

lemma mk_open (hf : IsoAbove f s) (op : IsOpen s) : ∃ (U : Space k) (i : U ⟶ X), Both f s i := by
  let j := (Y.onSet s).ι
  have e := range_ptMap_onSet s
  let a := pb.fst f j
  let b := pb.snd f j
  have h : a ≫ f = b ≫ j := (pb.isPullback f j).w
  have : IsIso b := hf.base_isIso (pb.isPullback ..) e.le
  refine ⟨_, a, hf, h.symm ▸ (OpenImm.of_isIso _).comp (openImm_onSet op), ?_⟩
  have r : Set.range (ptMap b) = Set.univ := (ptHomeo (asIso b)).surjective.range_eq
  rw [h, ptMap_comp', Set.range_comp, r, Set.image_univ]
  exact e

lemma sq (h : Both f s i) : IsPullback i (𝟙 _) f (i ≫ f) := by

  exact isPullback_of_app rfl (fun {_ _ _} _ e => e) fun _ _ z e =>
    ⟨z, h.iso.unique_app (fun p => h.range.le ⟨point z p, rfl⟩) e.symm, rfl⟩

lemma left (h : Both f s i) : OpenImm i :=
  h.right.base h.sq.flip

lemma range_left (h : Both f s i) : Set.range (ptMap i) = ptMap f ⁻¹' s := by
  rw [h.sq.range_ptMap, h.range]

lemma base {W : Space k} {a : W ⟶ X} {g : W ⟶ Z} {b : Z ⟶ Y}
    {j : V ⟶ W} {c : V ⟶ U} (h : Both f s i)
    (t : IsPullback a g f b) (r : IsPullback c j i a) :
    Both g (ptMap b ⁻¹' s) j where
  iso := h.iso.base t
  right := h.right.base (r.paste_vert t)
  range := by rw [(r.paste_vert t).flip.range_ptMap, h.range]

variable [ChartDimAPI k] [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartTopAPI k]
    {n : ℤ}

lemma top_ext (hx : PerfectQP X) (hy : PerfectQP Y)
    (e : Etale f) (d : DimLE Y n) (hit : Hits f n)
    {c c'} (hc : c ∈ grade Y n) (hc' : c' ∈ grade Y n) (eq : etPull f c = etPull f c') :
    c = c' := by
  apply topCoeff_ext hy d hc hc'
  intro y h
  obtain ⟨x, rfl⟩ := hit h
  obtain ⟨r, hr, w⟩ := topCoeff_etPull hx hy e d x
    ((hx.charted.hasDim_etale hy.charted e x).mp h)
  apply mul_left_cancel₀ hr.ne'
  rw [← w _ hc, ← w _ hc', eq]

lemma push_eq (h : Both f s i) (hx : PerfectQP X) (hy : PerfectQP Y) (p : BProper f)
    (d : DimLE Y n) (hit : ∀ y, HasDim y n → y ∈ s)
    {c c'} (hc : c ∈ grade X n) (hc' : c' ∈ grade Y n)
    (eq : etPull i c = etPull (i ≫ f) c') :
    BM.push f c = c' := by
  have hv := hx.openImm h.left
  have := hx.good
  have := hy.good
  have := hv.good
  refine top_ext hv hy h.right.etale d (fun x dx => h.range.ge (hit x dx))
    (BMLaws.push_grade p hc) hc' ?_
  rw [etPull_push hy hv hx h.right.etale h.sq.flip p, BMLaws.push_id, eq]

end Both

structure Draft (X : Space k) (n : ℤ) (s : Set X.Pt) : Prop where
  pqp : PerfectQP X
  dim : DimLE X n
  op : IsOpen s
  hit (x) : HasDim x n → x ∈ s

namespace Draft

variable [ChartDimAPI k] {f : X ⟶ Y} {n : ℤ} {s : Set Y.Pt}

lemma etale (h : Draft Y n s) (hx : PerfectQP X) (e : Etale f) :
    Draft X n (ptMap f ⁻¹' s) :=
  ⟨hx, hx.charted.dimLE_etale h.pqp.charted e h.dim, h.op.preimage (continuous_ptMap _),
    fun x d => h.hit _ ((hx.charted.hasDim_etale h.pqp.charted e x).mpr d)⟩

lemma localize (h : Draft Y n s) (e : OpenImm f) :
    Draft X n (ptMap f ⁻¹' s) :=
  h.etale (h.pqp.openImm e) e.etale

lemma patch {i : U ⟶ X} {j : Z ⟶ X} {t : Set X.Pt} (ot : IsOpen t)
    (op : OpenImm i) (hx : PerfectQP X) (u : Draft U n (ptMap i ⁻¹' t))
    (hz : Charted Z) {m : ℕ} (dz : DimLE Z m) (lt : (m : ℤ) < n)
    (cover : ∀ x, x ∈ Set.range (ptMap i) ∨ x ∈ Set.range (ptMap j)) :
    Draft X n t := by
  lift n to ℕ using (Int.natCast_nonneg _).trans lt.le
  have p (x) : dimCl x ≤ n ∧ (HasDim x n → x ∈ t) := by
    rcases cover x with ⟨y, rfl⟩ | ⟨y, rfl⟩

    · unfold HasDim
      rw [u.pqp.charted.dimCl_etale hx.charted op.etale]
      exact ⟨WithBot.coe_le_coe.mp (dim_le_iff.mp u.dim y), fun h => u.hit y h⟩
    · have lt' : (m : ℕ∞) < n := by exact_mod_cast lt
      have h := lt_of_le_of_lt (hz.dimCl_map_le hx.charted j y)
        (lt_of_le_of_lt (WithBot.coe_le_coe.mp (dim_le_iff.mp dz y)) lt')
      exact ⟨h.le, fun e => False.elim (h.ne ((hasDim_natCast ..).mp e))⟩
  exact ⟨hx, dim_le_iff.mpr (fun x => WithBot.coe_le_coe.mpr (p x).1), ot, fun x => (p x).2⟩

end Draft
end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
