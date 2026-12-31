module

public import OAI.NumberTheory.Langlands.Price.Scripts
import OAI.NumberTheory.Langlands.Price.SRCCut
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Cost density from scripts

Suppose a subcollection of objects, closed under taking price slices,
gives rise to arbitrary objects via strong-rank convergent presentations.
Then it's cost dense: cut high and low to make the strong convergence
into cost convergence.
-/

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology DG

variable {D : DGCat.{0}} [Stable D] {P : Price D.triCat}

private lemma cut_both {X Y : Diag seq D} {f : X ⟶ Y} (h : P.SRC f) (dc : P.DirectComplete)
    (p : ℝ) :
    (∃ A B, ∃ g : A ⟶ B, P.SRC g ∧
      (∀ i, Nonempty (P.upper p (X.ob i) ≅ A.ob i)) ∧
      (∀ i, Nonempty (P.upper p (Y.ob i) ≅ B.ob i))) ∧
    (∃ A B, ∃ g : A ⟶ B, P.SRC g ∧
      (∀ i, Nonempty (P.lower p (X.ob i) ≅ A.ob i)) ∧
      (∀ i, Nonempty (P.lower p (Y.ob i) ≅ B.ob i))) := by
  obtain ⟨_, _, ⟨_, _, t⟩, c⟩ := P.cut_seq p X
  obtain ⟨U, L, _, _, _, _, u, l, _, _, r, k⟩ :=
    h.cut dc tendsto_const_nhds (fun _ => le_refl p) t (fun i => ⟨(c i).high, (c i).low⟩)
  have d (i) : P.IsCut p (U.ob i) (Y.ob i) (L.ob i) :=
    ⟨(k i).1, (k i).2, (r.vertex i).ext⟩
  exact ⟨⟨_, _, _, u, fun i => (c i).upper, fun i => (d i).upper⟩,
    ⟨_, _, _, l, fun i => (c i).lower, fun i => (d i).lower⟩⟩

public lemma SRC.cost_piece {X Y : Diag seq D} {f : X ⟶ Y} (h : P.SRC f) (dc : P.DirectComplete)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a b i, ∃ g : P.piece a b (X.ob i) ⟶ Y.ob 0, P.cost g < ε := by
  obtain ⟨a, b, _, iy⟩ := P.bounded_lt (Y.ob 0)
  obtain ⟨_, _, _, src, sx, sy⟩ := (cut_both h dc a).1
  obtain ⟨A, B, g, sg, ax, by_⟩ := (cut_both src dc b).2
  let l (i) : P.piece a b (X.ob i) ≅ A.ob i :=
    (P.lower_iso b (sx i).some).some ≪≫ (ax i).some
  let r : B.ob 0 ≅ Y.ob 0 :=
    ((P.lower_iso b (sy 0).some).some ≪≫ (by_ 0).some).symm ≪≫ (P.piece_iso_self iy).some
  have s : P.Bounded A.ob :=
    ⟨a, b, fun i => ⟨P.high_iso (P.piece_ioc ..).1 (l i), P.low_iso (P.piece_ioc ..).2 (l i)⟩⟩
  obtain ⟨i, e⟩ := ((sg.seqConv s).error.eventually (gt_mem_nhds he)).exists
  let t := B.go (Nat.zero_le i)
  have : IsIso t := sg.isConst.go _
  refine ⟨a, b, i, (l i).hom ≫ atV g i ≫ inv t ≫ r.hom, ?_⟩
  rwa [P.cost_iso_comp, P.cost_comp_iso]

variable {R : DGCat.{0}} [Stable R] {j : Enh R D}

set_option backward.isDefEq.respectTransparency.types false in
public lemma Display.cost_dense
    {C : TriCat.{0}} {F : C ⥤ D.Obj} {Q : Price C}
    (d : Q.Display P F)
    (h : seq.Presents (P.Pres j) j) (dc : P.DirectComplete)
    (in_j : ∀ x, ∃ v, Nonempty (j.h.obj x ≅ F.obj v))
    (Y : D.Obj) (ε : ℝ) (he : 0 < ε) :
    ∃ v, ∃ f : F.obj v ⟶ Y, P.cost f < ε := by
  obtain ⟨c, _, ess⟩ := h.cone
  obtain ⟨z, ⟨t⟩⟩ := ess.mem_essImage Y
  have src : P.SRC (atV c.u z) :=
    (StrongSeq.src_iff z.2 dc).mpr (c.colim z)
  obtain ⟨a, b, i, g, e⟩ := src.cost_piece dc he
  obtain ⟨v, ⟨m⟩⟩ := in_j (z.val.ob i)
  let l := (P.piece_iso a b m).some ≪≫ (d.piece a b v).some
  refine ⟨_, l.inv ≫ g ≫ t.hom, ?_⟩
  rwa [P.cost_iso_comp, P.cost_comp_iso]
