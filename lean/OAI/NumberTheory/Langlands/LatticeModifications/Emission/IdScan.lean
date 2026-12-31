module

import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Recovering seed identities by scanning
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} {b : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
theorem mx_id (a : Grain M.N) :
    (Shoot.id M a).mx = MX.id M a.box := by
  funext _ _ x y
  cases x; cases y
  simp [MX.id,Mat.id,Mat.rows]
  rfl

theorem id_scan [CastLaw] [CanvasLaw] {L} (s : B.Production L b) (c : Seal.Mode)
    {i} (e : B.seeds.edge i i) (h : B.grove.mx _ e = MX.id _ _) :
    ((B.scene L).gen c).map e = 𝟙 _ := by
  obtain ⟨_,k⟩ := s.valid.scan c
  apply k.eq
  filter_upwards [k.live i] with t l
  have : B.stampMX (B.grove.mx _ e) t.val = MX.id _ _ := by
    rw [h,Playbill.stampMX,MX.wl_id,MX.wr_id]
    rfl
  have eq : B.roll.stroke e t = 𝟙 _ := by
    obtain ⟨_,_,r⟩ := s.verified.via
    change B.reader.map _ _ (B.stampMX _ _) = _
    rw [this]
    exact (r.id _ (s.toStocked.lit l)).2
  exact ⟨_,k.stroke e l l,eq.symm ▸ k.refl l⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
