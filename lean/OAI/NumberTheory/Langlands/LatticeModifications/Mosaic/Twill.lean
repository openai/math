module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelPair
import OAI.NumberTheory.Langlands.AG.QC.PShortSeq.ShortSeq

/-!
# Twill: strand classes as costs

On a tile the successive lattices within a polygon can be standardized
by powers of p so they form a descending path modifying one lattice.
Each quotient in this path has BK class given by the corresponding strand
of the carpet; we use the identification of *kernels* with flag subbundles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w) (b : a.Block)
open Space GhostSystem.Lat BK

abbrev ground (j : Fin (w.length+1)) (e : E) :=
  lat.family (a.tileChain p k ≫ chain.vertex p k w j ≫ pi.π _ e)

def row (v : b.val.Vertex) :=
  (a.ground p k (b.val.vertex v) b.val.factor).shrink (-b.val.power v)

variable {A : CommAlgCat.{0} k} [PerfectRing A p]

lemma row_tile {L : Lats p n E A} (F : a.LFlags L) (v : b.val.Vertex) :
    ((a.row p k b v).atPt F.tile).sub = flagPath (F b) v := by
  change (shrinkBy _ (lat.lattice ((toChain F).v (b.val.vertex v) b.val.factor).pt)).sub = _
  rw [lat.lattice_pt, ← Lat.shift_sub]
  exact congrFun ((assembled_toChain F).block b) v

lemma row_step (i : b.val.Edge) :
    Down (b.val.wt i) (a.row p k b i.castSucc) (a.row p k b i.succ) := by
  intro _ _ x
  obtain ⟨L,F,rfl⟩ := a.tile_present x
  unfold Lat.Down
  rw [row_tile, row_tile]
  exact downPath_flag _ (leg_p ..) i

variable [Finite E] [Grass.API]

abbrev thistle := a.thread p k ≫ a.tassel _ b

abbrev baseCoord := a.thistle p k b ≫ FlagB.π .. ≫ pi.π _ b.val.factor

abbrev rootFamily := lat.family (a.baseCoord p k b)

private lemma rootFlag (x : a.tile p k A) :
    ∃ F : a.LFlags (latSpace.lattices (((a.thread p k).app x).1)),
      F.tile = x ∧ ((a.thread p k).app x).2 =
        (fun c => latSpace.flags _ (latSpace.pt_lattices _) (F c)) := by
  obtain ⟨F,h⟩ := exists_flags x ((show ((a.tileBase p k).app x) =
      (((a.thread p k).app x).1) by rw [← thread_base]; rfl).trans
      (latSpace.pt_lattices _).symm)
  refine ⟨F, h, ?_⟩
  have e := (congrArg (a.thread p k).app h.symm).trans
    (a.thread_app F (latSpace.pt_lattices _))
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

lemma row_reach (v : b.val.Vertex) :
    Down (Fin.partialSum b.val.wt v) (a.rootFamily p k b) (a.row p k b v) := by
  intro _ _ x
  obtain ⟨F,h,-⟩ := rootFlag p k a x
  have e := row_tile p k a b F v
  rw [h] at e
  unfold Lat.Down
  rw [e]
  exact Lat.down_modify (L := (a.rootFamily p k b).atPt x) ((F b).project v)

lemma row_mem (v : b.val.Vertex) (x : a.tile p k A)
    (z : ((a.rootFamily p k b).atPt x).sub) :
    lat.residue (lat.pt_lattice ((a.baseCoord p k b).app x)) z ∈
      (FlagPoint.F ((a.thistle p k b).app x).2 v) ↔
      z.val ∈ ((a.row p k b v).atPt x).sub := by
  obtain ⟨F,h,e⟩ := rootFlag p k a x
  have h' := row_tile p k a b F v
  rw [h] at h'
  erw [h', ← lat.redEquiv_red]
  have ee : ((a.thistle p k b).app x).2 = _ := congrFun e b
  rw [ee]
  exact (latSpace.mem_flags b.val.factor (latSpace.pt_lattices _) (F b)
    (((a.rootFamily p k b).atPt x).red z) v).trans (tracks_flagPath (F b) v |>.mem z).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma row_short (v : b.val.Vertex) :
    QC.PShortSeq (((QC.pull (a.thistle p k b)).map (FlagB.ι _ _ v)))
      ((lat.reductionIso (a.baseCoord p k b)).inv ≫
        ((a.rootFamily p k b).π _ (a.row_reach p k b v).le).hom) := by
  apply QC.PShortSeq.of_perfect p (a.row_reach p k b v).hasRank.isBundle
  intro R _ x
  let e := lat.reductionIso (a.baseCoord p k b)
  constructor
  · exact FlagB.injective_ι _ _ v ((a.thistle p k b).app x)
  · intro w
    obtain ⟨z,hz⟩ := (a.rootFamily p k b).residue_surj x (e.inv.app x w)
    change ((a.rootFamily p k b).π _ (a.row_reach p k b v).le).hom.app x (e.inv.app x w) = 0 ↔ _
    rw [← hz, π_residue, (a.row_reach p k b v).proj_eq_zero,
      ← row_mem, ← lat.reductionIso_residue, hz, QC.hom_inv_app]
    exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, fun ⟨x,g⟩ => by rw [← g]; exact x.2⟩
  · exact (surjective_π _ _ _ x).comp fun _ => ⟨_, QC.inv_hom_app e x _⟩

lemma row_cost (i : b.val.Edge) :
    pull (a.thread p k) (cl (a.strand _ b i)) =
      (a.row_step p k b i).cost := by
  let bark := a.thistle p k b
  let H v := (Bund.pull bark).obj (FlagB.FB _ _ v)
  let U := (Bund.pull (bark ≫ FlagB.π ..)).obj (latSpace.residue p k n b.val.factor)
  have h (v) : cl U = cl (H v) + (a.row_reach p k b v).cost :=
    BK.seq (a.row_short p k b v)
  have e : cl (H i.castSucc) = cl (H i.succ) + pull (a.thread p k) (cl (a.strand _ b i)) := by
    rw [pull_cl]
    exact BK.seq ((FlagB.seq_F _ _ i).pull bark)
  have d := (h i.castSucc).symm.trans (h i.succ)
  rw [e, ← (a.row_reach p k b i.castSucc).cost_add (a.row_step p k b i), add_assoc] at d
  exact add_right_cancel ((add_left_cancel d).trans (add_comm ..))

section
omit [Grass.API]
variable {p k} {X Y : Space k} [PerfectLocal p X] [PerfectLocal p Y] {r t : ℕ}
  {L M : (GhostSystem.trivial p (GD.discrete X) n).Lat}
  {L' M' : (GhostSystem.trivial p (GD.discrete Y) n).Lat}

private lemma shrink_cost (d : ℤ) (h : Down r L M) {R S}
    (H : Down t R S) (l : R = L.shrink d) (m : S = M.shrink d) :
    h.cost = H.cost := by
  cases d with
  | ofNat d =>
    subst R S
    exact h.cost_shrink d H
  | negSucc d =>
    have z : (↑(d+1 : ℕ) : ℤ) + Int.negSucc d = 0 := add_neg_cancel _
    have i : L = R.shrink (d+1 : ℕ) := by rw [l, ← shrink_add, z, shrink_zero]
    have j : M = S.shrink (d+1 : ℕ) := by rw [m, ← shrink_add, z, shrink_zero]
    clear l m
    subst L M
    exact (H.cost_shrink (d+1) h).symm

lemma base_cost (f : Y ⟶ X)
    (d : ℤ) (h : Down r L M) (H : Down t L' M')
    (l : L' = (L.pull (GD.fromDiscrete _ f)).shrink d)
    (m : M' = (M.pull (GD.fromDiscrete _ f)).shrink d) :
    H.cost = pull f h.cost := by
  let u := GD.fromDiscrete (GD.discrete X) f
  refine (shrink_cost d (h.pull u) H l m).symm.trans ?_
  erw [Down.cost, Down.cost, pull_cl]
  exact BK.iso ((EQC.forget _).mapIso (asIso (L.toPull M h.le u)))
end

open chain.panel

lemma twill_cost (i : b.val.Edge) (h : (b.val.step i).factor = b.val.factor) :
    pull (a.thread p k) (cl (a.strand _ b i)) =
      pull (a.tileChain p k ≫ chain.edge p k w (b.val.edge i))
        (if b.val.forward then cl (top p k _) else cl (bottom p k _)) := by
  rw [row_cost]
  let j := b.val.edge i
  let s := w.get j
  have e : s.factor = b.val.factor := (b.val.step_factor i).symm.trans h
  let d := - b.val.power i.castSucc
  have corr : b.val.correction i = (b.val.step i).grShift := by
    classical
    cases hd : (b.val.step i).down <;> simp only [Polygon.correction, h, Step.grShift, hd] <;>
      simp
  split
  next hf =>
    refine base_cost _ d (down p k s) _ ?_ ?_
    · rw [row, Polygon.vertex_castSucc, ite_eq_left hf, ← e]; rfl
    · have hc : b.val.correction i = s.grShift := by rw [corr, Polygon.step, ite_eq_left hf]
      rw [row, Polygon.vertex_succ, ite_eq_left hf, ← e, Polygon.power_succ, hc, neg_sub', sub_neg_eq_add,
        shrink_add]; rfl
  next hf =>
    refine base_cost _ (d - s.grShift) ((down p k s).reverse s.grRank_le) _ ?_ ?_
    · rw [row, Polygon.vertex_castSucc, ite_eq_right hf, ← e]
      rw [show - b.val.power i.castSucc = d - s.grShift + s.grShift by simp [d], shrink_add]; rfl
    · have hc : - b.val.power i.succ = d - s.grShift + 1 := by
        rw [Polygon.power_succ, corr, Polygon.step, ite_eq_right hf]
        change -(_ - s.rev.grShift) = _
        rw [Step.grShift, Step.grShift, Step.rev_down]
        cases s.down <;> simp <;> omega
      rw [row, Polygon.vertex_succ, ite_eq_right hf, ← e, hc, shrink_add]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
