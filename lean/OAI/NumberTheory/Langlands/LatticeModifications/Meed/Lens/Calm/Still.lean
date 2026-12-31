module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Loose
import OAI.NumberTheory.Langlands.AG.Dense

/-! # Get an invariant section by constancy along the cylinder -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse _root_.CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace Lens.Calm
variable [PerfectRing k p] {F : Lens p X n} {M : s.Lat} {D b : ℕ}
  [PerfectLocal p X] [PerfectLocal p G.arr]
  (T : IntegralRelPic p k)
  [IntegralRelPicAPI p k] [FlagAPI] [ProperDescent k]

set_option backward.isDefEq.respectTransparency.types false in
lemma still
    (model : Hasse.Action.ModelAPI p k)
    (h : F.Calm M D) (near : M.Near (image h))
    (hq : F.Margin M D b) (hn : 0 < n) (hc : 2*b < p^D) {σ : Sig b n}
    (op : IsOpen (F.locus M D σ)) (P : ELine G)
    (e : P.cls = (2*exponent (p^D) n) • T.get M (image h)) :
    ∃ z : P.sheaf.val.Sec, P.sheaf.InvariantSec z ∧ z.nonvanishing = F.locus M D σ := by
  let f := base p G
  let u := clamp p G
  have ok : h.sweep.Shows (M.pull u) ((image h).pull u) :=
    fun _ _ y => (h.factor_blur y).ahead_eq.symm
  have eq := h.sweep_locus hq σ
  obtain ⟨z, nz, inv⟩ := loose T model ok (near.pull u) (h.margin hq) hn hc
    (eq.symm ▸ op.preimage (continuous_ptMap _)) _ (multiple T near e u)
  have live := nz.trans eq
  let t : P.sheaf.val.Sec := z.pull (start p G)
  refine ⟨t, ?_, (z.nonvanishing_pull (P.pull u).isLine.isBundle _).trans ?_⟩
  case refine_2 =>
    ext b
    rw [live, Set.mem_preimage, Set.mem_preimage, ← ptMap_comp,
      show start p G ≫ base p G = 𝟙 X from rfl, ptMap_id]
  refine (P.sheaf.inv_iff t).mpr (sec_ext p (P.isLine.isBundle.pull _)
    (PerfectLocal.perfectPresentation p _).reduced _ _ ?_)
  intro K _ _ _ _ _ a
  let x := G.src.app a
  let y := G.tgt.app a
  have hop (r w : swept p G (CommAlgCat.of k K)) (g : G.arr _)
      (j : G.Edge g (f.app r) (f.app w))
      (j' : turn (s.mat g) (h.sweep.mat r) = h.sweep.mat w) :
      P.sheaf.act j (z.eval r) = z.eval w :=
    inv (a := ⟨r, w, g, j⟩) ⟨rfl, rfl⟩ j'
  have edge : G.Edge a x y := ⟨rfl, rfl⟩
  let q (i) : P.sheaf.val.obj y := z.eval (walk a i)
  change P.sheaf.act edge (t.eval x) = t.eval y
  calc
    _ = q 1 := hop ((start p G).app x) (walk a 1) a edge (by rw [h.sweep_start, h.walk_one])
    _ = q 0 := by
      refine (along p (P.val.pull (pb.fst (𝟙 X) G.tgt)) z
        (U := ptMap (pb.fst (𝟙 X) G.tgt) ⁻¹' F.locus M D σ) ?_ ⟨(y, a), rfl⟩).symm
      refine live.trans ?_
      ext
      rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
    _ = t.eval y := by
      rw [← P.sheaf.act_id (q 0)]
      refine hop (walk a 0) ((start p G).app y) (G.id.app y) (G.edge_id y) ?_
      rw [h.walk_zero, h.sweep_start, s.mat_id, turn_id]

end Lens.Calm
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
