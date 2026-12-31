module

public import OAI.NumberTheory.Langlands.GM.LocalZ
public import OAI.NumberTheory.Langlands.GM.PlacedCut
public import OAI.NumberTheory.Langlands.GM.RoyalBasic
import OAI.NumberTheory.Langlands.GM.RoyalInstall

/-!
# Installing royal coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)


variable {G}

lemma Placed.install (p : Placed G) :
    ∃ x ∈ unitaryGrp ι, Royal (GM.changeGrp G x) :=
  let ⟨x,hx,h⟩ := p.hasCut.install (fun _ => p.star_mem)
  ⟨x, mem_unitaryGrp.mpr hx, h⟩

lemma Royal.mono {H : Subgroup (Aˣ)} (p : Royal G) (h : H ≤ G) (h' : idComp ℂ G ≤ H) :
    Royal H :=
  fun _ hx hc => p _ (hx.mono h) (fun t ht => hc t (ht.component.mono h'))
