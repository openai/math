module

public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.Storage

import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset
import OAI.NumberTheory.Langlands.RankUL.ULOps
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.Estimates

public section

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {A B W : C}
variable {J : Type} [Fintype J]

lemma Emb.app_pick (e : S.Emb T) (q : Mor W A) (p : S.pred A) (K : S.pred (A ⊗ₒ B)) :
    e (S.pick q p K) = T.pick q (e p) (e K) := by
  simp [pick]

lemma Emb.app_bin (e : S.Emb T) (p : J → S.pred A) (x : J → S.pred B) :
    e (S.bin p x) = T.bin (fun j => e (p j)) (fun j => e (x j)) := by
  simp [bin, pylon, RawPP.Hom.app_finset_inf]

variable {I : Type} {U : UFrame I}

lemma UL.cls_pick (Q : UL U (fun _ => S) T) (q : Mor W A) (p : I → S.pred A)
    (K : I → S.pred (A ⊗ₒ B)) :
    Q.cls (fun i => S.pick q (p i) (K i)) = T.pick q (Q.cls p) (Q.cls K) := by
  simp [pick]

lemma UL.cls_bin (Q : UL U (fun _ => S) T) (p : J → I → S.pred A)
    (x : J → I → S.pred B) :
    Q.cls (fun i => S.bin (fun j => p j i) (fun j => x j i)) =
      T.bin (fun j => Q.cls (p j)) (fun j => Q.cls (x j)) := by
  unfold bin
  simp only [pylon, ← UL.cls_lcyl, ← UL.cls_cyl, ← RankUL.cls_sup, ← RankUL.cls_finset_inf]

universe u
lemma shared_origin {ι : Sort u} (i₀ : ι) {Y : ι → WireSys C} [S.Attained]
    (e : ∀ i, S.Emb (Y i)) (x : ∀ i, (Y i).pred B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (W : C), 0 < S.mass W ∧
      ∃ z, ∀ i, dist (e i z) ((Y i).ten.lcyl W (x i)) ≤ ε * S.mass W) :
    ∃ y, ∀ i, e i y = x i := by
  have hm : (e i₀).range.mem (x i₀) := by
    apply (e i₀).attainClosed_range
    intro ε hε
    obtain ⟨W,hW,z,hz⟩ := h (ε/2) (by positivity)
    refine ⟨W,(e i₀) (S.map (tBraid W B).hom z), by rwa [← (e i₀).mass_eq], ⟨_,rfl⟩, ?_⟩
    rw [RawPP.Hom.app_map, ← TensorPP.braid_lcyl, RankPP.dist_map_hom, dist_comm,
      ← (e i₀).mass_eq]
    exact (hz _).trans_lt (mul_lt_mul_of_pos_right (by linarith) hW)
  obtain ⟨y,hy⟩ := hm
  refine ⟨y, fun i => dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun d hd => ?_) dist_nonneg)⟩
  obtain ⟨W,hW,z,hz⟩ := h (d/2) (by positivity)
  apply le_of_mul_le_mul_left _ hW
  rw [(e i).mass_eq, ← (Y i).dist_lcyl]
  refine (dist_triangle _ (e i z) _).trans ?_
  rw [← Emb.app_lcyl, Emb.dist_app, dist_comm, ← (e i₀).dist_app, Emb.app_lcyl, hy]
  refine (add_le_add (hz i₀) (hz i)).trans ?_
  rw [← (e i).mass_eq]
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WireSys
