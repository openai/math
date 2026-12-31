module

public import OAI.NumberTheory.Langlands.WireSys.Limit
public import OAI.NumberTheory.Langlands.Porthole.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
import OAI.NumberTheory.Langlands.Aperture
import OAI.NumberTheory.Langlands.Wires.Window
import OAI.NumberTheory.Langlands.Porthole.Emb.Temper
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Hearing a podium
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place

open scoped Ac

open Law

variable [PortCriterion] [ModelAPI] [RankGenerationAPI] [ZoomKit]
  [RankQuotients.{0}] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]

open Filter

variable {B : Backdrop} [Abel B.N] [Measured B.N] [TensorMeasured B.N]
variable {d : Podium B}

theorem Issuer.audible (t : Issuer d) (rote :
    ∀ {v : ℝ} (hv : 0 < v), (d.A.R.port hv).active.Rote d.emb) : t.sys.Audible := by
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  have le : U.f ≤ atTop := Ultrafilter.of_le _
  let w : ℕ → ℝ := fun i => (i:ℝ) + 1
  have pos (i) : 0 < w i := by dsimp [w]; positivity
  have tend : Tendsto w U.f atTop :=
    tendsto_atTop_mono' _ (.of_forall fun i => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.mono_left le)
  refine WireSys.audible_of_specs U (fun i => t.issue (pos i))
    (fun _ => t.tendsto_issue_dist w tend pos _) ?_
  intro i
  let o := d.A.R.ocular ⟨_,pos i⟩
  have nr := o.widen.reflectRote (rote (pos i)) (by
    intro y hy
    simp_rw [d.A.R.port_rank]
    exact Wires.Rich.has_rank y hy)
  exact (o.narrow.audible_of_rote _ nr (d.A.W.panel_covers _) o.w).reflect
    ((o.widen.inv o.surj).pull d.emb)

end OAI.NumberTheory.Langlands.LatticeModifications.Place
