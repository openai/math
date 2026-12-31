module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bounce

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.WT
open AG Space Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    {d : Dial S σ} {d' : Dial T τ} {i : R.I}
    {f : Chord (A.usingLabels B.D) σ B τ}
    {p : Freight ((A.usingLabels B.D).alcove d) (B.chamber d').chart f}
    {g : Chord B τ (A.usingLabels B.D) σ}
    {q : Freight (B.alcove d') ((A.usingLabels B.D).alcove d) g}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}

theorem Accord.recoil {r M}
    (a : Accord A B d' i LinearMap.id p (.scale r) j e e' M)
    (h : r ≠ 0)
    (back : q.Recoil p) (z) :
    q.Bridge LinearMap.id (.scale r⁻¹)
      (measure B d' i j e' (M z))
      (measure (A.usingLabels B.D) d i j e z) := by
  have k := (a.shipped z).reverse (a.left.stable z) back a.freight a.ga
  have e := (a.paid z).exact (by simp)
  rw [Edition.Into.enlarge_rfl] at e
  rw [e] at k
  have s := k.smul ((r : ℂ)⁻¹)
  erw [Interval.ratio, inv_smul_smul₀ (by exact_mod_cast h : (r:ℂ) ≠ 0)] at s
  refine (Edition.Into.refl ((A.usingLabels B.D).chamber d)).bridge a.a0.body a.hd s ?_
  rw [Edition.Into.enlarge_rfl]
  unfold ChartBook.Close
  erw [Interval.ratio,Rat.cast_inv,sub_self]
  exact Submodule.zero_mem _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
