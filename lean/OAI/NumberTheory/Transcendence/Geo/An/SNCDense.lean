module

public import OAI.NumberTheory.Transcendence.Geo.An.Set
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import Mathlib.Topology.Connected.PathConnected
import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! # Density of the analytic complement of an SNC divisor
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

open Filter Set Topology OAI.NumberTheory.Transcendence.Analytic

variable {X S : Scheme.{0}} {ι : Type}

lemma SNC.dense_an {f : X ⟶ S} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (s : S.pt ℂ) :
    Dense {x : f.An s | ∀ i, x.1.support ∉ (D i).support} := by
  intro x
  rw [mem_closure_iff_frequently]
  obtain ⟨n,e,hx,he⟩ := (h.sncAt x.1.support).exists_anChart (x := x)
  let I := active x.1.support D
  let U : Set ((I → ℂ) × Cn n) := (univ.pi fun _ => {0}ᶜ) ×ˢ univ
  have dense : Dense U := (dense_pi _ fun _ _ => dense_compl_singleton _).prod dense_univ
  have freq := mem_closure_iff_frequently.mp (dense (e x))
  rw [← e.map_nhds_eq hx, frequently_map] at freq
  refine (freq.and_eventually (e.open_source.eventually_mem hx)).mono ?_
  rintro y ⟨hne,hy⟩ i hi
  obtain ⟨a,ha⟩ := (he y hy i).mp hi
  exact hne.1 ⟨i,a⟩ trivial ha

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.SFT

open Set

variable {S : Scheme.{0}} {X U : SFT S} {ι : Type}

lemma denseRange_an_of_snc {D : ι → X.X.IdealSheafData} (h : X.π.SNC D)
    (f : U ⟶ X) [SurjectiveOnStalks f.hom]
    (hf : ∀ x, (∀ i, x ∉ (D i).support) → x ∈ range f.hom)
    (s : S.pt ℂ) :
    DenseRange (f.an s) := by
  unfold DenseRange
  rw [f.range_an]
  exact (h.dense_an s).mono fun _ hx => hf _ hx

lemma pathConnectedSpace_pt_of_snc {D : ι → X.X.IdealSheafData} (h : X.π.SNC D)
    (f : U ⟶ X) [SurjectiveOnStalks f.hom]
    (hf : ∀ x, (∀ i, x ∉ (D i).support) → x ∈ range f.hom)
    (s : S.pt ℂ) [ConnectedSpace (U.pt s)] :
    PathConnectedSpace (X.pt s) := by
  have := h.smooth
  have := OAI.NumberTheory.Transcendence.Analytic.CManifold.lpc (X.pt s)
  rw [pathConnectedSpace_iff_connectedSpace]
  rw [connectedSpace_iff_univ, ← (denseRange_an_of_snc h f hf s).closure_range]
  exact (isConnected_range (f.an s).continuous).closure

end AlgebraicGeometry.SFT
