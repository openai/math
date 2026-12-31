module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Edition
import OAI.NumberTheory.Langlands.MeadowOpen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape Profile

variable {R : Roster} (S : Shape R) (l : ℕ) [NeZero l]

/-- Right-hand factors on all matrix blocks, in the change
used by `edition`. Cf. `Actor.Fits.act`, `Actors.act`,
`Badge.act`. -/
def right {A : R.Alg} (v : S.loft l A) : S.Matrices (R.Jet ⊤ A) :=
  fun i => (Actors.outgoing ((wing_fits ⊤ v).actor i))⁻¹

/-- These are exactly increments given by digit parameters,
acting on the right. -/
structure Deployment : Prop where
  shape : OpenImm (S.loftIncl l)
  origin (A : R.Alg) (p : pt R.k A) :
    (S.loftIncl l).app ((S.loftOrigin l).app p) = fun _ => 0
  edit (A : R.Alg) (v : S.loft l A) (b : S.Block) (e : b.Factors)
      (i j : Fin b.count) (n : ℕ) :
    ((Gauge.matrix ((right S l v).block b) e - 1) i j).coeff n (by simp) =
      (if h : n < l then
        Increment.pad ((S.loftIncl l).app v) (⟨b,e,i,j⟩,⟨n,h⟩)
        else 0) ^ (R.p ^ n)

open Increment

lemma deployment : Deployment S l where
  shape := loft_open.2
  origin A p := by funext; exact map_zero _
  edit A v b e i j n := by
    have hr : right S l v = Matrices.map JetRing.of (roll v.2) := by
      funext i
      change (VertexData.map JetRing.of (Actors.outgoing (crew v.2 i)⁻¹))⁻¹ =
        VertexData.map JetRing.of (roll v.2 i)
      erw [map_inv, map_inv, inv_inv, outgoing_crew]
    rw [hr, Matrices.block_map]
    rw [Gauge.matrix_map,matrix_block_roll,map_add,map_one, Pi.add_apply,
      Pi.one_apply, add_sub_cancel_left]
    change (JetRing.of (raw (pad v.1) _)).coeff _ _ = _
    rw [JetRing.coeff_of,← WittVector.digit_pow,digit_raw]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
