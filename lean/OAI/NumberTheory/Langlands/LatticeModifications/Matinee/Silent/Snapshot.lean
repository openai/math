module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Silent

/-! # Exact compatibility through silent chambers -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Matinee

open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

theorem Silent.compare {F : Matinee b} (w : F.Silent) (v : F.Valid)
    (sb : b.Scaffold) {I : Interval} {u z}
    (h : b.Montage I u z) :
    v.redeem u = I.ratio • v.redeem z := by
  let := sb.ample
  obtain ⟨_,x,m⟩ := (sb.active.and h).exists
  obtain ⟨_,_,⟨p,q⟩,⟨r,s⟩,loss⟩ := m x
  rw [q v,s v]
  refine rune_ext fun l => ?_
  rw [map_smul,v.at_kiosk x 0 l p, v.at_kiosk x 0 l r]
  exact sub_eq_zero.mp (w.no_loss v x loss 0 l)

end OAI.NumberTheory.Langlands.LatticeModifications.Matinee
