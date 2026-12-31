module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Tester face readings

A staged pencil recovers the fare at a face parameter as long as the
stencil maps a neighborhood of the probe parameter into the closed tube.
This holds e.g. if each direction is in the closed cone.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab Filter Topology

variable {ι σ : Type} {S : Test ι} {C : DGCat.{0}} [Stable C]

class RFLaw [Probe.PricingAPI] : Prop where
  read {ι σ : Type} {S : Test ι} {d} {C : DGCat.{0}} [Stable C] [Fintype σ]
    {g : σ → ℕ} {s : Stencil σ ι} {α : Diag (Probe.shape ℚ g) S.T} {w : σ → ℂ}
    (P : {p : Price C.triCat // p.Complete}) {h} :
    S.Rich d → S.Staged α s → w ∈ Probe.upper → (∀ᶠ u in 𝓝 w, s.route u ∈ S.cone.ctube) →
    ∀ X, (Probe.price g P w).fare ((α.pre C).obj X) =
      (S.venue P.val h).P.fare (s.route w) X
  packet {ι : Type} {S : Test ι} {d} {C : DGCat.{0}} [Stable C] {P : Price C.triCat} {h a} :
    S.Rich d → P.Complete → S.rank a = 1 →
    ∀ X, P.fare ((S.atPacket C a).obj X) =
      (S.venue P h).P.fare (-rc (qr (S.label a))) X

variable [Probe.PricingAPI] [RFLaw] {d : ℕ} {h : S.Feasible C}

theorem Rich.fare_packet (r : S.Rich d) {P : Price C.triCat} (p : P.Complete)
    {a} (ha : S.rank a = 1) (X) :
    P.fare ((S.atPacket C a).obj X) = (S.venue P h).P.fare (-rc (qr (S.label a))) X :=
  RFLaw.packet r p ha X

variable [Fintype σ] {g : σ → ℕ} {s : Stencil σ ι}
    {α : Diag (Probe.shape ℚ g) S.T} {w : σ → ℂ}

theorem Staged.fare (a : S.Staged α s) (r : S.Rich d)
    (P : {p : Price C.triCat // p.Complete})
    (hw : w ∈ Probe.upper) (hs : ∀ᶠ u in 𝓝 w, s.route u ∈ S.cone.ctube) (X) :
    (Probe.price g P w).fare ((α.pre C).obj X) = (S.venue P.val h).P.fare (s.route w) X :=
  RFLaw.read P r a hw hs X

theorem Staged.fare_of_dir (a : S.Staged α s) (r : S.Rich d)
    (P : {p : Price C.triCat // p.Complete})
    (hw : w ∈ Probe.upper) (hs : ∀ i, S.cone.NN (qr (s.dir i))) (X) :
    (Probe.price g P w).fare ((α.pre C).obj X) = (S.venue P.val h).P.fare (s.route w) X :=
  a.fare r P hw (mem_of_superset ((orthant σ).open_tube.mem_nhds hw) fun _ hu =>
    (Stencil.safe_iff.mpr hs).maps_closed ((orthant σ).tube_subset_ctube hu)) X

end OAI.NumberTheory.Langlands.LatticeModifications.Test
