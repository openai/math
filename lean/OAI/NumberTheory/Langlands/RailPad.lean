module

public import OAI.NumberTheory.Langlands.LMS.Rail.RailGeo
public import OAI.NumberTheory.Langlands.PadDefs
public import OAI.NumberTheory.Langlands.EN.SwapDefs
public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.EN.PullSwap
import OAI.NumberTheory.Langlands.EN.Swap
import OAI.NumberTheory.Langlands.EN.Compass.CompassSwap
import OAI.NumberTheory.Langlands.PullControl
import OAI.NumberTheory.Langlands.EN.Geo.Embed.EmbedControl
import OAI.NumberTheory.Langlands.Pad

/-! # Rails inherit splitting via a larger (oversized) kit -/

namespace OAI.NumberTheory.Langlands

open EN

variable {K L : LabelKit}

public theorem EN.Geo.Embed.swapSplit {G H : Geo K} (e : G.Embed H)
    (he : ∀ A, Function.Surjective (e.app (A := A))) (h : SwapSplit H) :
    SwapSplit G := by
  intro A B x hx
  obtain ⟨y,z,k⟩ := h (e x) (by simpa using congrArg e.app hx)
  obtain ⟨y,rfl⟩ := he _ y
  obtain ⟨z,rfl⟩ := he _ z
  exact ⟨y,z,by rwa [← e.inj,e.map_tens]⟩

namespace LMS.Rail

variable {C : Ac.{0}} [Tensor C] [Rows C] [CenterAPI.{0}]
    {S : LMS C} {f : KitFun K L} {F : SGFun L.groupoid (Row.core C)}

private noncomputable def embed :
    (S.centerGeo (f.sg.seq F)).Embed ((S.centerGeo F).pull f) where
  app x := x
  map_zero _ := rfl
  map_push _ _ := rfl
  map_tens {A B} _ _ := Subtype.ext (S.act_trans (F.mulIso _ _) (F.iso (f.mul A B)) _)
  isometry _ := isometry_id

variable {c} (h : S.Rail (f.sg.seq F) c)

public theorem swapSplit (ha : Absorb L) (hp : ∀ A B, S.Pad (F.row A) (F.row B)) :
    SwapSplit h.geo :=
  h.compass.swapSplit (embed.swapSplit (fun _ x => ⟨x,rfl⟩)
    (SwapSplit.pull (PadDescend.swapSplit (S.center_padDescend F hp) ha) f))

public theorem hasControl [Control (S.centerGeo F)] : Control h.geo :=
  (h.compass.embed.trans embed).control

end LMS.Rail
end OAI.NumberTheory.Langlands
