module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PatchLaws
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigSheet
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Rig.RigTilt

/-!
# Conclusion on a wave of rigs
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

namespace Rig.Wave

variable {K P : GField} {r : Request K P}
variable {I : Type} {F : Filter I}
    {D : I → ℝ} {R : I → AR (weights P)} {S : ∀ i, (R i).Stationary}
    {B : ∀ i, Rig r (D i) (S i)} (h : Wave F B)
variable (p : PatchThm.{0})

include h p

private lemma wild (v : r.V) :
    PlaceDiagram.EarlyWild F (fun i => (B i).placeDiag v)
      r.world v (r.phase v.val) K.d where
  sheet {_} _ {_} hx {_} hs _ _ hw _ ha hu {_ _} ht := h.sheet v hx hs hw ha hu ht
  reset {_} _ {_} ha {_ _} hyx hxy hy {_} hs _ _ _ _ ha' {_} hb hf {_} hc {_ _} ht :=
    h.reset v ha hyx hxy hy hs ha' hb hf hc ht
  coincide s {_ _} hw hu {_ _} hx hy {_} sh le {_ _} ht dep :=
    h.coincide p v s hw hu hx hy sh le ht dep
  defect s {_} hw {_ _ _} hx {_} hs {_ _} ht := h.defect p v s hw hx hs ht
  tilt := h.tilt p v

private lemma ordinary (v : r.V) (hv : v ∈ r.world.ordinary) :
    PlaceDiagram.EarlyOrdinary F (fun i => (B i).placeDiag v)
      r.world v K.d where
  cover {_} _ s {_ _} _ hJ := h.cover v hv s hJ
  sheet {_} _ {_} hx {_} hs {w} hw J hJ ht {_ _} hl := by
    obtain ⟨a,u⟩ := r.sheet_uniform v hv hJ ht w
    exact h.sheet v hx hs (fun _ => hw) a u hl
  forward s {_ _ _ _} hw hu hj hk hp {_ _} dep := h.forward p v hv s hw hu hj hk hp dep
  reverse {x} _ {s} _ {_ _ _ _ _} hu' hu hw hj hk hp {_ _ _} ht dep wide :=
    h.reverse p v hv s x hu' hu hw hj hk hp ht dep wide

private lemma ready : Ready F B where
  wild := h.wild p
  valid := {
    injective := Subtype.val_injective
    weights _ := rfl
    len_row := h.len_row
    basic := h.basic
    ordinary := h.ordinary p _
    marker v := h.marker v
    move v {x} _ {s} _ w J z a b :=
      Filter.Eventually.of_forall fun i => (B i).move v s w J x z a b
  }

end Rig.Wave

public theorem rig_thm (p : PatchThm.{0}) : RigThm := by
  intro _ _ _ _ _ _ _ _ _ h
  exact h.ready p

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
