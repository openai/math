module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NKit
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.An.ConnectivitySpec
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Positive

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti
open SP

theorem SP.Kit.assemblyStep (p : Positive)
    [AnRegular] [Analytic.Connectivity] (h : ProjectiveRanks) : Kit where
  path X := by
    have hc : ConnectedSpace X.pt := (Analytic.Connectivity.conn_iff X.alg qc).mpr X.connected
    have : StronglyLocallyContractibleSpace X.pt := (X.alg.bettiRegular qc).slc
    exact pathConnectedSpace_iff_connectedSpace.mpr hc
  finite X := X.alg.mvFinite qc
  ranks := h qc
  positive {X} e := by
    obtain ⟨g,hg,hh⟩ := p
    obtain ⟨x,hx⟩ := hh X (ι := e.ι) e.map e.closed
    exact ⟨x,g,hg,hx⟩

end OAI.NumberTheory.Transcendence.MixedTate.Andre
