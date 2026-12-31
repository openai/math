module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
public import OAI.NumberTheory.Langlands.LatticeModifications.CounterLedger

/-!
# Map of yaw coordinates

The vertical block of the rational label matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
open Lab


variable {R R' : Roster} {S : Shape R} {T : Shape R'} {σ τ : Type}
  {P : Counter S σ} {Q : Counter T τ} [Finite σ]

def yaw (f : Map P Q) : P.Yaw →ₗ[ℚ] Q.Yaw :=
  Q.costs.vert.comp (f.mat.comp (P.costs.pair.comp (LinearMap.inr ..)))

namespace Good
variable {f : Map P Q} (h : f.Good) (q : Q.Healthy)
include h q

lemma mat_pair (x : σ → ℚ) (a : P.Yaw) :
    f.mat (P.costs.pair (x,a)) = Q.costs.pair (f.base x,f.yaw a) := by
  refine Q.costs.label_ext (h.width_mat q _) ?_
  have : P.costs.pair (x,a) = P.hor x + P.costs.pair (0,a) := by
    change _ = P.costs.pair (x,0) + _
    rw [← map_add, Prod.mk_add_mk, zero_add, add_zero]
  rw [this, map_add, map_add, h.mat_hor q]
  exact zero_add _

lemma vert_mat (z : P.ι → ℚ) :
    Q.costs.vert (f.mat z) = f.yaw (P.costs.vert z) := by
  rw [← P.costs.pair_parts z, h.mat_pair q]
  rfl

lemma cost_yaw (a : P.Yaw) :
    Q.costs.cost (qr (f.yaw a)) = f.fee (P.costs.cost (qr a)) := by
  let z := P.costs.pair ((0 : σ → ℚ),a)
  change Q.fee (qr (f.mat z)) = f.fee (P.fee (qr z))
  rw [← h.qr_mat q, f.fee_vec q]

lemma yaw_val (d : P.E) : f.yaw d.1 = (h.depth q d).1 := by
  have cost : Q.costs.cost (qr (f.yaw d.1)) = Q.costs.cost (qr (h.depth q d).1) :=
    (h.cost_yaw q d.1).trans (h.eCost_depth q d).symm
  exact funext fun i => Rat.cast_injective (α:=ℝ) (congrFun (q.full.bijective.1 cost) i)

lemma yaw_mem {a : P.Yaw} (ha : a ∈ P.costs.E) : f.yaw a ∈ Q.costs.E := by
  let d : P.E := ⟨a,ha⟩
  change f.yaw d.1 ∈ _
  rw [h.yaw_val q]
  exact (h.depth q d).2

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Map
