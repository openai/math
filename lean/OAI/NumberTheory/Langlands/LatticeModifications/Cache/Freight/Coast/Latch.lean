module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Coast

/-! Old-layout permanence covers payload slots for any new stamps at the old markers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}


namespace Coast
variable {n : S.Records}
variable (c : Coast (x.resize A) U F m) {t : Stamp (x.machine n)}
variable (k : ∀ᶠ i in U.f, m.kit i ≤ n.kit i)
variable (e : t.mark = (permanent x U F m).mark)
include c k e

theorem fits {p : Batch (x.machine m).N} (a : Allowed U m.kit F p.use)
    (u : (permanent x U F m).Fits (m.station U F) p) :
    t.Fits (n.station U F) p := by
  have text : t.text = (permanent x U F m).text := by unfold Stamp.text; rw [e]
  unfold Stamp.Fits
  rw [text]
  have stamp : Allowed U m.kit F (permanent x U F m).text := c.scale.allowed
  change ∀ᶠ i in U.f, (n.kit i).Before _ _
  filter_upwards [k,u,a.valid,stamp.valid] with i ki ui vu vs
  intro y hy z hz
  unfold Kit.score
  rw [← ki.2 y (vu hy), ← ki.2 z (vs hz)]
  exact ui y hy z hz

theorem fits_seed {v} (g : (garden (x.resize A) U F m).Grown v) :
    t.Fits (n.station U F) v.box :=
  let h := c.setup.parcel (⟨_,g⟩,0)
  c.fits k e h.allowed (c.setup.stamp.2 _ h.allowed h.usage.spare)

theorem fits_packet (p : Packet (x.resize A) U F m) :
    t.Fits (n.station U F) p.val.box :=
  have h : (leaf (x.resize A) U F m).edict.loom.OK _ := p.2
  c.fits k e h.allowed (c.setup.stamp.2 _ h.allowed h.usage.spare)

