module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Dual
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.PD.Defs
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.PD.An

/-! # Analytification of a PD pair
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

open OAI.NumberTheory.Transcendence.Betti

variable [AnRegular] {S : Scheme.{0}} {D U X : SFT S} {i : D ⟶ X} {j : U ⟶ X}
    {d : ℕ}

lemma TruePair.supportPair (h : TruePair i j) (s : S.pt ℂ) :
    SupportPair (i.an s) (j.an s) where
  regular := X.bettiRegular s
  regular_bd := D.bettiRegular s
  embedding := (h.closed_an s).isEmbedding
  openEmbedding := h.open_an s
  cover := (h.range_an s).ge

lemma PDPair.compactPair (h : PDPair i j d) (s : S.pt ℂ) :
    CompactPair (i.an s) (j.an s) d where
  toSupportPair := h.toTruePair.supportPair s
  disjoint := by rw [h.toTruePair.range_an]; exact disjoint_compl_right
  compact := have := h.proper; X.π.compactSpace_an s
  dim := h.pureDim s

end AlgebraicGeometry.SFT
