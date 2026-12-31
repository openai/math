module

public import OAI.NumberTheory.Langlands.LatticeModifications.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.Brick
public import OAI.NumberTheory.Langlands.LatticeModifications.SingleTop
import OAI.NumberTheory.Langlands.AG.Vent.VentCup
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! # Amount as crust coefficient -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch
open AG Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
  [JetOrientation p k n E] [ChainOrientation p k n E]
  [MarkerOrientation p k n E]
variable [JetOrientationLaws p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientationLaws p k n E]
variable [MarkerProper p k n E] [DropHomotopy p k n E] [Finite E]
  [JetAcyclic p k n E] [Dome p k n E] [ChernAPI k] [chain.BrickMass p k n E]
  [SingleTop p k n E] [GradeLaw (Space k)]

lemma amount_iff (r : MarkRange w a t l) {x : pt k ⟶ marked p k σ w}
    (hx : marked.MapsBounded x a) (d : ∀ s ∈ w, s.rank = 1) (m : ℚ) :
    amount t l x = m • (1 : A (pt k)) ↔
      crust t l x = m • A.pull (returnLeg.path ..) (chain.brick p k w) := by
  let f := latSpace.F p k n 1 σ
  let z := latSpace.stdHom p k n E
  obtain ⟨X,i,k₀,p₀⟩ := obtain_pb (pb.snd (chain.src p k w) f) z
  obtain ⟨Y,j,e,q⟩ := obtain_pb (returnLeg.drop w l f (𝟙 _)) i
  obtain rfl := Subsingleton.elim k₀ X.toPt
  have u : BHomotopy e :=
    ⟨_, _, (returnLeg.strong_orientDrop ..).base q, vent.fiber p₀ q⟩
  have b : Function.Bijective (A.pull e) := u.bijective (.id _) (.id_vert e)
  obtain ⟨α,h⟩ := b.surjective (A.pull j (crust t l x))
  have ha : α.HasDegree (wordDim w) := by
    apply u.degree (.id _) (.id_vert e)
    rw [← A.pull_apply,h]
    exact (crust_degree r hx).pull _
  have s := p₀.paste_horiz (pb.isPullback ..)
  let I := ((chain.orient p k w).base s).integral
  have e₀ : amount t l x = I α := by
    rw [amount, ← then_crust r hx, returnLeg.orient, vent.mass_cup _ p₀ q h, Op.base_base]
  let v := A.pull (i ≫ pb.fst ..) (chain.brick p k w)
  have iv : I v = 1 := by
    rw [show I v = _ from ((chain.orient ..).pull_integral (chain.src_proper ..) s _).symm,
      chain.brick_mass p k w d,map_one]
  have ej := uAtlas.detect_std (Nat.cast_pos.mp (r.pos.trans_le r.le))
    (Vent.top_square p₀ q vent.over)
  have path : j ≫ returnLeg.path .. = e ≫ i ≫ pb.fst .. := q.w_assoc (pb.fst ..)
  rw [e₀, ← ej.eq_iff, ← h, map_smul, ← A.pull_comp, path,A.pull_comp]
  change I α = _ ↔ A.pull e α = m • A.pull e v
  rw [← map_smul, b.injective.eq_iff, ← iv, ← map_smul]
  refine ⟨fun g => sub_eq_zero.mp (SingleTop.detect d s ?_ ?_), congrArg I⟩
  · exact Op.mem_graded.mp (Submodule.sub_mem _ (Op.mem_graded.mpr ha)
      (Submodule.smul_mem _ m (Op.mem_graded.mpr ((chain.brick_degree ..).pull _))))
  · exact (map_sub I _ _).trans (sub_eq_zero.mpr g)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
