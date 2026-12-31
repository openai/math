module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Frill
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TwillSplitting

/-!
# Pale trials are well lit
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) [Finite E]
open BK

variable {X Y : Space k}

lemma pull_hom_cl (g : Y ⟶ X) (M N : Bund X) :
    pull g (BK.hom (cl M) (cl N)) = BK.hom (pull g (cl M)) (pull g (cl N)) := by
  rw [hom_cl, pull_cl, pull_cl, pull_cl, hom_cl]; rfl

variable [Grass.API] (f : X ⟶ a.tile p k) (h : a.IsPale p k f)

include h in
lemma pull_frill :
    pull f (cl ⟨_, (a.frill_rank p k).isBundle⟩) =
      ∑ b : a.Block, ∑ i, ∑ j ∈ Finset.Ioi i, ∑ r, ∑ s,
        (b.val.mult i r * b.val.mult j s) • BK.hom
          (cl (a.glimmer p k f (b.val.edge i) r).bund)
          (cl (a.glimmer p k f (b.val.edge j) s).bund) := by
  have e : cl ⟨_, (a.frill_rank p k).isBundle⟩ =
      pull (a.thread p k) (cl ⟨_, (a.hasRank_nilradical _).isBundle⟩) :=
    by rw [pull_cl]; rfl
  rw [e, ← pull_comp, cl_nilradical]
  simp only [map_sum]
  simp only [pull_hom_cl, pull_comp, strand_splits p k a f h]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => ?_
  rw [map_sum BK.hom]
  have e (u : Bool → BK X →+ BK X) (q) : (∑ r, u r) q = ∑ r, u r q :=
    map_sum (AddMonoidHom.eval q) u .univ
  rw [e]
  simp only [map_sum, map_zsmul, AddMonoidHom.smul_apply, mul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

omit [Grass.API] in
lemma total_linepair (L M : QC.Line X) :
    (BK.total (BK.hom (cl L.bund) (cl M.bund))).toMul = cLine (c1 M - c1 L) := by
  let Q : QC.Line X := ⟨_, QC.HasRank.homObj (E := L.bund) L.isLine M.isLine⟩
  have e : c1 Q = _ := c1_homObj L M
  apply Units.ext
  rw [hom_cl, total_cl, coe_cLine, ← e]
  exact totalChern_line Q

include h

omit [Grass.API] in
lemma glimmer_root (b : Polygon w) (i : b.Edge) (r : Bool) :
    c1 (a.glimmer p k f (b.edge i) r) = root (a.tint p k f) b i r := by
  rw [glimmer, root]
  split
  · exact gleam_tint p k a f h _
  · exact c1_blank k

lemma pale_lit : a.WellLit p k f := by
  let Q : Bund (a.tile p k) := ⟨_, (a.frill_rank p k).isBundle⟩
  have e : (BK.total (pull f (cl Q))).toMul = a.series (a.tint p k f) := by
    unfold Q
    rw [pull_frill p k a f h]
    simp only [map_sum, map_zsmul, toMul_sum, toMul_zsmul, total_linepair,
      glimmer_root p k a f h, series, seriesBlock]
  rw [pull_cl] at e
  intro i
  rw [c, ← e, total_cl, coeff_totalChern]
  exact (chern_pull Q.property f i).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
