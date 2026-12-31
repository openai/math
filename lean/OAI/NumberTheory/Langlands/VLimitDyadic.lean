module

public import OAI.NumberTheory.Langlands.DyadicKMAPI
public import OAI.NumberTheory.Langlands.LMS.VLimitAPI
import OAI.NumberTheory.Langlands.BT.Limit

/-!
# Dyadic powers through tight ultralimits
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands

section
variable {I : Type*} {u : Ultrafilter I}
    {X : I → Type*} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)] [∀ i, BTMetric (X i)]
    {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]
    {L : BT.Limit u X Y}
    {a b : ∀ i, X i} {x y : Y}

lemma BT.Limit.Rep.dist_le_of_ae_le (ha : L.Rep a x) (hb : L.Rep b y) {c}
    (h : ∀ᶠ i in u, dist (a i) (b i) ≤ c) : dist x y ≤ c := by
  obtain ⟨d, hd⟩ := ha.bounded.exists_tendsto_dist hb.bounded
  exact (ha.dist_le hb hd).trans (le_of_tendsto hd h)

end

namespace LMS.VLimit

variable {I : Type*} {u : Ultrafilter I}
    {C : I → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
    {D : Ac} [Tensor D] [Rows D] {R : Row.Limit u C D}
    {S : ∀ i, LMS (C i)} {T : LMS D}
    {a : ∀ i, Row (C i)} {A : Row D}
    {xs : ∀ i, S i (a i)} {x : T A} {ha : R.Rep a A}


lemma row_dyadic (ha : R.Rep a A) (k : ℕ) :
    R.Rep (fun i => (a i).dyadic k) (A.dyadic k) := by
  induction k with
  | zero => exact ha
  | succ k ih => exact R.rep_mul ih ih

lemma rep_dyadic (L : VLimit R S T) (hx : (L.row ha).Rep xs x) (k : ℕ) :
    (L.row (row_dyadic ha k)).Rep (fun i => (S i).dyadic (xs i) k) (T.dyadic x k) := by
  induction k with
  | zero => exact hx
  | succ k ih => exact L.rep_mul ih ih

end LMS.VLimit
end OAI.NumberTheory.Langlands
