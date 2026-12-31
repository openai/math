module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Retrospect
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleRedeem

/-! # Redemption in retrospect -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Retrospect

open _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    {I : Type} {u : Filter I} [u.NeBot] {G : I → Matinee b} {F : Matinee b}
    (h : Retrospect u G F)

set_option backward.isDefEq.respectTransparency.types false in
theorem kiosk {X} (x : b.shelf.Active X) {r} (hr : r ∈ boxOffice (b.q X)) :
    Tendsto (fun i => (h.year i).kiosk x r) u (𝓝 (h.valid.kiosk x r)) := by
  induction hr using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨_,e,rfl⟩ := e
    simp_rw [Valid.chip_kiosk]
    exact h.movie x e
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add _ _ _ _ g k => simp_rw [map_add]; exact g.add k
  | smul c _ _ g => simp_rw [map_smul]; exact g.const_smul _

theorem redeem (sb : b.Scaffold) {z} (hz : z ∈ b.purse) :
    Tendsto (fun i => (h.year i).redeem z) u (𝓝 (h.valid.redeem z)) := by
  let := sb.ample
  induction z using Germ.inductionOn with | _ s =>
  obtain ⟨_,x,e,k⟩ := (sb.active.and ((redemption sb s hz).and (hz.1 s rfl))).exists
  simp_rw [e x]
  exact h.kiosk x (k x)

end OAI.NumberTheory.Langlands.LatticeModifications.Matinee.Retrospect
