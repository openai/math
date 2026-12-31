module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.TensorDefect
import OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse.Shrunk
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Loc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Roof
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Loss truncation through passage

A simultaneous version of the manuscript's truncation lemma. Also a
simplification of the tensor-square estimate via subadditivity of tensor
degree defect and good-family exactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse.Bounded

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}

private lemma roof_iff (A B D : S.Bundle) (f : Mor A.gen B.gen)
    (v : Mor D.obj A.obj) (w : Mor D.obj B.obj) :
    A.Roof B f v w ↔ D.map A v ≫ₐ f = D.map B w := by
  rw [Bundle.map, Bundle.map, Mor.seq_assoc, D.iso.inv_isIso.cancel_left]
  exact Iff.rfl

variable {P Q : Pulse p} (h : P.Bounded)
include h

private lemma roof_transport {W C} (c : Bridge p W C)
    (v : ∀ i, Mor (W i).obj (P.X i).obj)
    (w : ∀ i, Mor (W i).obj (P.Y i).obj)
    (hv : ∀ i, (P.X i).Roof (P.Y i) (P.f i) (v i) (w i)) :
    P.A.Roof P.B P.g (c.mor P.x v) (c.mor P.y w) := by
  rw [roof_iff _ _ C]
  have a := (c.GenMor_mor P.x v).seq h.graph
  have e := Eventually.of_forall (f := U.f)
    (fun i => (roof_iff _ _ (W i) ..).mp (hv i))
  exact (a.congr e).unique (c.GenMor_mor P.y w)

omit h in
private lemma roof_epi {C L : S.C} {v : Mor C P.A.obj} {w : Mor C P.B.obj}
    (hv : P.A.Roof P.B P.g v w) {u : Mor P.A.obj L} (he : ShortExactA v u)
    [IsTorsion L] :
    P.A.Rat P.B P.g ∧ ∃ e : Mor L P.loss', e.Epic := by
  have hg : (S.η.map v).Epic := by
    rw [Mor.epic_iff_range, (S.exact he).exact.range,
      IsTorsion.zero.eq_to (S.η.map u), Mor.ker_zero]
  have hr := hv.rat hg
  have hle : u.ker ≤ P.dom'.proj.ker := by
    rw [← he.exact.range, Sb.ker_proj]
    exact hr.le_domain hv
  refine ⟨hr, he.epic.desc _ hle, ?_⟩
  exact Mor.Epic.of_seq (f := u) (by rw [Mor.Epic.seq_desc]; exact Sb.proj_epic _)

private lemma cover (m : GoodModel p)
    {j : ∀ i, Sb (P.dom i).obj} (hj : P.Shrunk j) :
    P.A.Rat P.B P.g ∧
    ∃ L, Nonempty (GoodBridge m (fun i => P.subloss i (j i)) L) ∧
      IsTorsion L ∧ ∃ e : Mor L P.loss', e.Epic := by
  let c := p.bridge hj.ui
  let v := fun i => P.src i (j i)
  choose w hw using fun i => h.roof i (j i)
  have hr := h.roof_transport c v w hw
  have hd : Good U (fun i => P.subloss i (j i)) :=
    ⟨_, _, hj.ui, P.x.ui, Eventually.of_forall fun i => ⟨_, _, P.short i (j i)⟩⟩
  let L := m.f ⟨_, hd⟩
  let l : GoodBridge m _ L := m.bridge hd
  have ht : IsTorsion L := by
    rw [← S.rk_eq_zero]
    refine tendsto_nhds_unique l.rank (hj.rank.congr fun i => ?_)
    show _ - _ = _
    exact sub_eq_iff_eq_add'.mpr ((R i).rk_exact (P.short i (j i)))
  have he := (c.good m).mor_short (P.x.good m) l
    (Eventually.of_forall fun i => P.short i (j i))
  rw [Bridge.good_mor] at he
  obtain ⟨hg,e⟩ := roof_epi hr he
  exact ⟨hg,L,⟨l⟩,ht,e⟩

variable [U.CI] [∀ i, (R i).Coherent] [GoodModelAPI]

theorem limit_rat : P.A.Rat P.B P.g := by
  obtain ⟨j,hj⟩ := h.exists_shrunk
  obtain ⟨m⟩ := GoodModelAPI.model p
  exact (h.cover m hj).1

theorem tensor_loss (k : Q.Bounded)
    (h0 : ∀ᶠ i in U.f, IsZeroA (P.loss i ⊗ₒ Q.loss i)) :
    IsZeroA (P.loss' ⊗ₒ Q.loss') := by
  obtain ⟨m⟩ := GoodModelAPI.model p
  obtain ⟨j,hj⟩ := h.exists_shrunk
  obtain ⟨l,hl⟩ := k.exists_shrunk
  obtain ⟨_,X,⟨x⟩,tx,e,he⟩ := h.cover m hj
  obtain ⟨_,Y,⟨y⟩,ty,g,hg⟩ := k.cover m hl
  have ht : Tendsto (fun i => defect (P.subloss i (j i)) (Q.subloss i (l i)))
      U.f (𝓝 (defect X Y)) :=
    (x.tensor y).deg.sub ((x.deg.mul y.rank).add (x.rank.mul y.deg))
  have tz : IsZeroA (X ⊗ₒ Y) := by
    apply (defect_torsion ..).mp
    apply le_of_tendsto ht
    filter_upwards [h0] with i hi
    have := h.torsion i
    have := k.torsion i
    refine (defect_peel _ _ (hj.bundle i) _).trans ?_
    rw [defect_symm]
    refine (defect_peel _ _ (hl.bundle i) _).trans ?_
    rw [defect_symm]
    exact (defect_torsion (P.loss i) (Q.loss i)).mpr hi
  have hp := ((S.rightExact_right Y).map_epic he).seq
    ((S.rightExact_left _).map_epic hg)
  exact hp.cancel.mp ((tz.eq_from _).trans (tz.eq_from _).symm)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Truncation.Pulse.Bounded
