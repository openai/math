module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.LowestProof
import OAI.NumberTheory.Transcendence.Geo.An.SNCConnected

/-!
# Lowest weight theorem
-/

public section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

lemma SnPair.connectedPreimageBasis {S : Scheme} (s : S.pt ℂ) (B : SnPair S) :
    TopSite.ConnectedPreimageBasis (B.j.an s) := by
  intro U y hy
  obtain ⟨V,hv,o,l,hc⟩ := SFT.exists_connected_an_of_snc B.snc B.j
    (fun x => (B.range x).mpr) s y _ (U.isOpen.mem_nhds hy)
  exact ⟨⟨V,o⟩,hv,l,hc⟩

open Geo

namespace Cell

lemma sn_W_min [Mixed] {K : Type} [Field K] (s : K →+* ℂ) (B : SNC K)
    (k : Type) [Field k] [CharZero k] (i : ℤ) :
    (single B.U).W s k i i = LinearMap.range (pullB (Sp.pt s) k i (singleMap B.j)) :=
  sn_W_min_of_connected s B (B.connectedPreimageBasis _) k i

end Cell

theorem Geo.Lowest.assemblyStep [Mixed] [Betti.Poincare] [Betti.AnRegular] [Resolution] :
    Lowest :=
  Lowest.of_connected fun _ B => B.connectedPreimageBasis _

end OAI.NumberTheory.Transcendence
