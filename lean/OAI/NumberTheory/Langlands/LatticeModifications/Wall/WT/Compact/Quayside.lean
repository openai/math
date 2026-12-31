module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Captain

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open AG Space Lab _root_.CategoryTheory Filter
open Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)] [PlateauAPI R]

theorem Compact.bridge_dial (h : Compact A d i j e) (k : (charged R).Good A)
    (b : A.Body) (a : A.Armed)
    {D : Dial S τ} {f} (w : d.Includes D f) (v : d.Valid) (t : D.Valid) (z) :
    (Freight.widen (A.alcove d) (A.alcove D) f).Bridge LinearMap.id .equal
      (measure A d i j e z) (measure A D i j e z) := by
  have c : (Freight.widen (A.alcove d) (A.alcove D) f).Carries
      (measure A d i j e z) (measure A D i j e z) := by
    rw [measure, measure, ← k.tally_dial b a v t w]
    exact (chamber_into A w).carries b v (scaffold b a v) (h.stable z)
  refine (Edition.Into.refl (A.chamber D)).bridge b t c ?_
  rw [Edition.Into.enlarge_rfl]
  unfold ChartBook.Close
  erw [show Interval.ratio .equal = 1 from rfl,one_smul,sub_self]
  exact Submodule.zero_mem _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
