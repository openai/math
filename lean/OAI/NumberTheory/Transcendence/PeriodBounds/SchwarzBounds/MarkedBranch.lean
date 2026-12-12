module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PacketHeight

/-!
# A branch with markings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open MarkedSystems HodgeBounds Matrix Filter _root_.Topology

variable {H J : Hall} {I : Type}

/-- Marked points for a leaf at home and return. -/
structure MarkedOrbitBranch (H : Hall) (I : Type) extends Branch H I where
  x : H.Mark
  y (i : I) : leaf.P i → H.Mark
  loc_x : H.loc x = pt
  loc_y ⦃i⦄ (p : Pick leaf i) : H.loc (y i p.site) = toBranch.returnPt p.has

namespace MarkedOrbitBranch
variable (b : MarkedOrbitBranch H I) {i : I}

/-- Mark at return, depending only on the embedding of the data field. -/
def plays (p : Pick b.leaf i) : H.Mark := b.y i p.site

lemma plays_spec (p : Pick b.leaf i) (a : H.A) :
    p.aut (H.loc b.x a) = H.loc (b.plays p) a := by
  rw [b.loc_x, plays, b.loc_y, Branch.returnPt_apply]

def coord : H.A →+* qbar :=
  b.pt.toRingHom.codRestrict qbar (fun x => b.mem_closure x)

/-- Following a base map. -/
@[implicit_reducible] def pass (f : Pass H J) : MarkedOrbitBranch J I where
  toBranch := { b.toBranch.map f.toHom with leaf := b.leaf }
  x := f.lift b.x
  y i s := f.lift (b.y i s)
  loc_x := by rw [f.loc_lift, b.loc_x]; rfl
  loc_y _ p := by rw [f.loc_lift, b.loc_y]; rfl

variable {ι : Type} (𝓕 : Filter ι)

def Clusters (b : ι → MarkedOrbitBranch H I) : Prop :=
  ∀ s ∈ 𝓝 H.zero, ∀ᶠ n in 𝓕, ∀ ⦃i⦄ (p : Pick (b n).leaf i), (b n).plays p ∈ s

lemma Clusters.pass {𝓕} {b : ι → MarkedOrbitBranch H I} (h : Clusters 𝓕 b) (f : Pass H J) (hf : f.Pointed) :
    Clusters 𝓕 (fun n => (b n).pass f) := by
  intro s hs
  rw [← hf] at hs
  exact h _ ((f.lift.continuous.tendsto _) hs)

end MarkedOrbitBranch

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
