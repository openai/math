module
public import OAI.NumberTheory.RankCircuits.Rich.Zone
public import OAI.NumberTheory.RankCircuits.HX.Image

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}

-- Keep ambient assumptions uniform
set_option linter.unusedSectionVars false
variable {X Y Z : I → C.Obj} {U : ∀ i, (X i).Sub} {V : ∀ i, (Y i).Sub}
variable (hx : Petit X) (hy : Petit Y) (hz : Petit Z) (hu : Richly U) (hv : Richly V)

namespace Descends
variable {f : ∀ i, κ.Arr (X i).wire (Y i).wire}
    (hf : Petit f) (q : ∀ i, Descends (X i) (Y i) (f i))
include hx hy hf

include hu in
@[rich] theorem rich_push : Richly (fun i => (q i).push (U i)) := by unfold push; rich

include hv in
@[rich] theorem rich_pull : Richly (fun i => (q i).pull (V i)) := by unfold pull; rich

end Descends

namespace Obj.Sub
include hu hv in
@[rich] theorem rich_prod : Richly (fun i => (U i).prod (V i)) := by unfold prod; rich

variable {R : ∀ i, (X i ×ₕ Y i).Sub} (hr : Richly R)
include hx hy hr

@[rich] theorem rich_dom : Richly (fun i => (R i).dom) := by unfold dom; rich

@[rich] theorem rich_range : Richly (fun i => (R i).range) := by unfold range; rich

@[rich] theorem rich_inv : Richly (fun i => (R i).inv) := by unfold inv; rich

@[rich] theorem rich_vert : Richly (fun i => (R i).vert) := by unfold vert; rich

@[rich] theorem rich_ker : Richly (fun i => (R i).ker) := by unfold ker; rich

include hu in
@[rich] theorem rich_relImage : Richly (fun i => (R i).relImage (U i)) := by unfold relImage; rich

include hv in
@[rich] theorem rich_relPreimage : Richly (fun i => (R i).relPreimage (V i)) := by
  unfold relPreimage; rich

include hz

@[rich] theorem rich_after {S : ∀ i, (Y i ×ₕ Z i).Sub} (hs : Richly S) :
    Richly (fun i => (S i).after (R i)) := by unfold after; rich

@[rich] theorem rich_pair {S : ∀ i, (X i ×ₕ Z i).Sub} (hs : Richly S) :
    Richly (fun i => (R i).pair (S i)) := by unfold pair; rich

end Obj.Sub

namespace Hom

variable {f : ∀ i, X i ⟶ₕ Y i} (hf : Richly (fun i => (f i).graph))
include hx hy hf

include hu in
@[rich] theorem rich_image : Richly (fun i => (f i).image (U i)) := by unfold image; rich

include hv in
@[rich] theorem rich_preimage : Richly (fun i => (f i).preimage (V i)) := by unfold preimage; rich

@[rich] theorem rich_ker : Richly (fun i => (f i).ker) := by unfold ker; rich

@[rich] theorem rich_range : Richly (fun i => (f i).range) := by unfold range; rich

@[rich] theorem twoway_rank : TwoWay (fun i => (f i).rank) := by unfold rank; rich

end Hom
end OAI.NumberTheory.RankCircuits.HX
