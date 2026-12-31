module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.Sextant
import OAI.NumberTheory.Langlands.LatticeModifications.Lookout
import OAI.NumberTheory.Langlands.LatticeModifications.Wharf

/-! # Looking out through Witt frames -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}


variable (c : S.Center) {A B : R.Alg}
open _root_.OAI.NumberTheory.Langlands.Witt Polygon Profile

lemma visual_spot [PerfectRing A R.p] (x : S.Matrices (WittVector R.p A))
    {y} (φ : A ⟶ B)
    (e : (chain R.p R.k c.profile.word).map φ (x c.i).steps.pt = y) :
    (c.a.heading ..).eval y = 0 ↔ c.chisel (Matrices.map
      (φ.hom.toRingHom.comp WittVector.constantCoeff) x) = 0 := by
  have r : Route (Lat.power R.p A 1) (c.strip x) (x c.i).walker := fun i => (x c.i).walker_succ i
  have hp : algebraMap (WittVector R.p A) (Ghost R.p A) R.p = (Lat.power R.p A 1).val := by simp
  have hm : (x c.i).steps.placements = quay (WittVector ..) (x c.i).walker := by
    funext i j
    change ((x c.i).steps.v i.val j).sub = _
    rw [VertexData.steps_v]; rfl
  rw [chisel,c.a.cutters_iff_test,c.strip_map]
  rw [show (c.a.heading ..).eval y = 0 ↔ ∀ b : c.a.Block, (b.val.horizon ..).app y = 0 from
    ⟨fun h b => congrArg QC.happ (congrFun h b), fun h => funext fun b => QC.happ_ext (congrFun (h b))⟩]
  refine forall_congr' fun b => ?_
  have hb := r.port b.val (leg_p ..) (Ghost.witt_injective ..) hp
  rw [← hm,← b.val.orbit_normPath] at hb
  rw [hb.lookout φ e,b.val.map_test,map_zero]

  rfl

lemma raw_spot {l : ℕ∞} (h : S.Fits 1 l) (x : S.atlas l B) :
    (c.a.heading ..).eval ((S.run h ≫ S.locate 1 c.i).app x) = 0 ↔
      (c.seed h.right_pos).ideal.zeros.mem ((S.page l).app x) := by
  have e := (S.seat 1 ≫ S.locate 1 c.i).naturality (core.proj ..)
    (S.track 1 (S.carrier h.right_pos x))
  rw [S.locate_track] at e
  rw [run,Category.assoc,comp_app]
  refine (c.visual_spot _ _ e.symm).trans ?_
  rw [c.mem_seed]
  have he : front h.right_pos x =
      Matrices.map WittVector.constantCoeff (S.carrier h.right_pos x) := by
    conv_lhs => rw [← S.of_carrier h.right_pos x]
    erw [front,← Matrices.map_comp]
    exact congrArg (fun f => Matrices.map f _) (RingHom.ext (JetRing.residue_of h.right_pos))
  erw [show (S.page l).app x = (S.table l).map (core.proj ..) x from rfl,front_map,he]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
