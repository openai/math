module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Grow
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Relay
public import OAI.NumberTheory.Langlands.Active.Rote
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Reading an Extension grown from a Hoist

We tie the annual raw entries and actions back to the larger system.
Also transport the rank-testing credential `Rote`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Hoist
open scoped Ac

variable {N K L : Ac} [Tensor N] [Tensor K] [Tensor L]
  {S T : Store} {W : Stock N S}

section boost

variable {V : Stock L T} {F : TFun N L} (m : Hoist W (V.pull F))
  (d : m.Designation)
  (t : TFun K N)
variable [QLinear K] [(W.pull t).Sound] (h : (W.pull t).Prepared)

/-- Rank Boost operations are those of the precomposed Hoist.
The evaluation, push and target category already agree by definition. -/
theorem grow_active : ((m.grow d).rankBoost t h).active = (m.pre t).active :=
  active_ext (fun _ _ f Z => (m.remount.pre t).push_wr f Z)

theorem grow_covers (r s) (hr : (m.grow d).Marked r s) {X Y : K}
    (f : Mor (m.composite (t X)) (m.composite (t Y))) :
    ((m.grow d).rankBoost t h).covers r s f ↔
      V.stored.Supports (d.seed r) (X := F (t X)) (Y := F (t Y)) ((m.pre t).read f) := by
  rw [Extension.rankBoost_covers _ _ _ hr]
  exact (m.adjusted_supports ..).trans (supports_pull ..)

end boost

variable {V : Stock N T} (m : Hoist W V)

private theorem conjugate_rank {X Y : N} (f : Mor (m.composite X) (m.composite Y)) :
    (len V.C).rk f = (len V.C).rk (switch m.iso f) := by
  change _ = (len V.C).rk ((m.iso.app _).inv ≫ₐ f ≫ₐ (m.iso.app _).hom)
  rw [Length.rk_epic_seq _ (m.iso.app _).inv_epic,
    Length.rk_seq_monic _ f (m.iso.app _).hom_monic]

open Law

private theorem trial (r : TFun K N)
    {X : N} {n} (g : Fin n → Mor (m.composite X) (m.composite X)) (q : Fmt K (Fin n)) :
    (len V.C).rk (m.active.trial r g q) =
    (len V.C).rk (V.A.trial r (fun i => m.read (g i)) q) := by
  rw [m.conjugate_rank]
  apply congrArg (len V.C).rk
  unfold Active.trial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [switch_seq, switch_map, switch_wr]

theorem grow_rote (d : m.Designation)
    [Abel K] [Measured K] (r : TFun K N) (h : V.A.Rote r) :
    (m.grow d).V.A.Rote r := by
  change m.adjusted.A.Rote r
  rw [m.adjusted_active]
  change m.active.Rote r
  intro X n g
  simp only [m.trial]
  rw [(len V.C).iso (m.iso.app X)]
  exact h n _

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Hoist
