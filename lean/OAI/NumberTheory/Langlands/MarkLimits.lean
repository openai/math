module

public import OAI.NumberTheory.Langlands.JensenMarks
public import OAI.NumberTheory.Langlands.Rack.DeleteAPI.Delete
import OAI.NumberTheory.Langlands.BLine.BoxBasic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Deleting spectators, uniform closure of marks
-/

public section

namespace OAI.NumberTheory.Langlands

open BLine Rack Filter Set Topology

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

private lemma factor {y y' : S B} (hy : S.Centered y) (hy' : S.Centered y') (x x' : S A) :
    dist x x' ≤ dist (S.mul x y) (S.mul x' y') ∧
    dist y y' ≤ dist (S.mul x y) (S.mul x' y') :=
  ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (hy.dist_mul_sq_right hy' x x').symm) dist_nonneg,
   le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (hy.dist_mul_sq_right hy' x x').symm) dist_nonneg⟩

namespace Rack.Mark

variable {Ω : Type v} {J : JensenTest Ω} {g : Gens S Ω}
  {x : Ω → S A} {y : Ω → S B}

lemma swap (h : Mark J S g (fun s => S.mul (x s) (y s))) :
    Mark J S g (fun s => S.mul (y s) (x s)) := by
  simpa only [LMS.act_mulComm] using h.act (.mulComm _ _)

variable [DeleteAPI.{u,v}]

lemma delete (h : Mark J S g (fun s => S.mul (x s) (y s))) (hy : ∀ s, S.Centered (y s)) :
    Mark J S g x := by
  intro m hm hmax
  have hv := h hm hmax
  refine DeleteAPI.left hmax hv ?_ hy
  obtain ⟨M,hM⟩ := (hmax.1.bounded hv).dist_le (S.mul 0 0)
  exact .of_dist_le fun s => (factor (hy s) (S.centered_zero _) _ _).2.trans (hM s)

lemma delete_pure [S.Pure] (h : Mark J S g (fun s => S.mul (x s) (y s)))
    (hy : (fun s => rk (y s)) ∈ J.h) :
    Mark J S g x := by
  have hn : (fun s => -rk (y s)) ∈ J.h := J.h.neg_mem hy
  have hx := h.shift hn
  simp_rw [← LMS.mul_shift] at hx
  exact hx.delete fun _ => S.centered_shift _

end Rack.Mark

namespace Jensen

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K] {U : Set (BLine K)}
  {g : Gens S K} {x : K → S A} {y : K → S B}

lemma RegOn.delete (h : RegOn U (fun z => S.mul (x z) (y z)))
    (hU : IsOpen U) (hy : ∀ z, pt z ∈ U → S.Centered (y z)) :
    RegOn U x where
  cont z hz := by
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_iff_dist_tendsto_zero.mp (h.cont z hz))
    have e := (tendsto_pt_cn _).eventually (hU.eventually_mem hz)
    rw [cn_pt] at e
    exact e.mono fun _ hw => (factor (hy _ hw) (hy _ hz) _ _).1
  bounded p hp := by
    obtain ⟨M,h⟩ := h.bounded p hp
    use M
    filter_upwards [(tendsto_pt_cn p).eventually (hU.eventually_mem hp), h] with z hz h
    exact (factor (hy _ hz) (S.centered_zero _) _ _).1.trans (by simpa using h)

namespace MarkOn

lemma swap (h : MarkOn S U g (fun z => S.mul (x z) (y z))) :
    MarkOn S U g (fun z => S.mul (y z) (x z)) := by
  simpa only [LMS.act_mulComm] using h.act (.mulComm _ _)

variable [DeleteAPI.{u,v}]

lemma delete (h : MarkOn S U g (fun z => S.mul (x z) (y z)))
    (hU : IsOpen U) (hy : ∀ z, pt z ∈ U → S.Centered (y z)) :
    MarkOn S U g x :=
  ⟨h.reg.delete hU hy, fun hb T => (h.mark hb T).delete (fun z => hy _ (hb z.2))⟩

lemma delete_pure [IsAlgClosed K] [S.Pure] (h : MarkOn S U g (fun z => S.mul (x z) (y z)))
    (hU : IsOpen U) (hy : HarmOn U (fun z => rk (y z))) :
    MarkOn S U g x := by
  have hx := h.shift hy.neg
  simp_rw [← LMS.mul_shift] at hx
  exact hx.delete hU fun _ _ => S.centered_shift _

end MarkOn

lemma SignedOn.of_approx_rdist {i : Side} (hx : RegOn U x)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, SignedOn S b.set g i w ∧
      ∀ z, pt z ∈ b.set → rdist (x z) (w z) ≤ ε) :
    SignedOn S U g i x := by
  refine ⟨hx, fun {b} hb T => signed_of_approx (hx.hasBound_sample hb) ?_⟩
  intro ε he
  obtain ⟨w,hw,k⟩ := h b hb _ (half_pos he)
  refine ⟨_, hw.signed Subset.rfl T,
    (add_le_add ?_ (T.source.le_const ?_ ?_)).trans_eq (add_halves ε)⟩
  · refine le_trans ?_ (k _ T.center.2)
    cases i
    · exact gap_le_rdist ..
    · exact (gap_le_rdist ..).trans_eq (rdist_comm ..)
  · have bx := hx.hasBound_sample hb
    have bw := hw.reg.hasBound_sample (b := b) Subset.rfl
    cases i
    · exact bw.btGap bx
    · exact bx.btGap bw
  · intro z
    refine le_trans ?_ (k _ z.2)
    cases i
    · exact (gap_le_rdist ..).trans_eq (rdist_comm ..)
    · exact gap_le_rdist ..

lemma MarkOn.of_approx_rdist [NatTransferWorks.{u,v}] (hx : RegOn U x)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, MarkOn S b.set g w ∧
      ∀ z, pt z ∈ b.set → rdist (x z) (w z) ≤ ε) :
    MarkOn S U g x :=
  have hs i : SignedOn S U g i x := .of_approx_rdist hx fun b hb ε he =>
    let ⟨_,hw,k⟩ := h b hb ε he
    ⟨_,hw.signed i,k⟩
  .of_signed (hs _) (hs _)

variable [IsAlgClosed K]

lemma SignedOn.of_approx {i : Side} (hU : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, SignedOn S b.set g i w ∧
      ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) :
    SignedOn S U g i x := by
  refine .of_approx_rdist (.of_approx ?_) ?_
  · intro p hp ε he
    obtain ⟨b,hp,hb⟩ := exists_box (hU.mem_nhds hp)
    obtain ⟨w,hw,k⟩ := h b hb ε he
    exact ⟨w, hw.reg.mono (singleton_subset_iff.mpr (interior_subset hp)),
      ((tendsto_pt_cn p).eventually (mem_interior_iff_mem_nhds.mp hp)).mono (fun z hz => k z hz)⟩
  · intro b hb ε he
    obtain ⟨w,hw,k⟩ := h b hb ε he
    refine ⟨w,hw, fun z hz => (BTMetric.rdist_le_dist ..).trans ?_⟩
    simpa using k z hz

lemma MarkOn.of_approx [NatTransferWorks.{u,v}] (hU : IsOpen U)
    (h : ∀ b : Box K, b.set ⊆ U → ∀ ε > 0, ∃ w, MarkOn S b.set g w ∧
      ∀ z, pt z ∈ b.set → dist (x z) (w z) ≤ ε) :
    MarkOn S U g x :=
  have hs i : SignedOn S U g i x := .of_approx hU fun b hb ε he =>
    let ⟨_,hw,k⟩ := h b hb ε he
    ⟨_,hw.signed i,k⟩
  .of_signed (hs _) (hs _)

end Jensen
end OAI.NumberTheory.Langlands
