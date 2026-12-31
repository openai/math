module

public import OAI.NumberTheory.Langlands.SmRep.HasSatake.Smooth
public import OAI.NumberTheory.Langlands.SphericalRepresentations
public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr

/-!
# Spherical classification and Satake parameters (interface)

For a spherical irreducible smooth representation the minimum data are
the multiset of roots: the cuspidal support consists of rank one unramified
letters, all blocks have height zero, and the uniformizer values match the
minuscule Hecke eigenvalues via elementary symmetric functions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

/-- The uniformizer value for an unramified letter. -/
def BZ.Letter.root (l : Letter K) : ℂ :=
  l.toIrr.central (uniformizer K)

lemma BZ.Letter.root_ne_zero (l : Letter K) : l.root ≠ 0 :=
  Units.ne_zero _

/-- Satake roots, intended for spherical irreducibles. -/
def BZ.Irr.satake (x : Irr K) : Multiset ℂ :=
  x.support.map Letter.root

lemma BZ.Irr.zero_notMem_satake (x : Irr K) : 0 ∉ x.satake := by
  rintro h
  obtain ⟨l,-,he⟩ := Multiset.mem_map.mp h
  exact l.root_ne_zero he

namespace Satake

/-- Data at a spherical irreducible. -/
structure Data (x : Irr K) : Prop where
  unramified : ∀ l ∈ x.support, l.Unramified
  ht : ∀ s ∈ x.blocks, s.ht = 0
  blocks : x.blocks = x.support.map Letter.toSeg
  hasSatake : x.rep.HasSatake x.satake
  finrank : Module.finrank ℂ (x.rep.fixed (maxK x.rank K)) = 1
  ext {y : Irr K} : y.Spherical → x.satake = y.satake → x = y
  dual : x.dual.Spherical
  dual_satake : x.dual.satake = x.satake.map (·⁻¹)
  twist {χ : LocalChar K} : χ.Unramified → (x.twist χ).Spherical
  twist_satake {χ : LocalChar K} : χ.Unramified →
    (x.twist χ).satake = x.satake.map ((χ (uniformizer K) : ℂ) * ·)

lemma Data.card {x : Irr K} (h : Data x) : x.satake.card = x.rank :=
  h.hasSatake.card

variable (K) in
/-- The classification data over a nonarchimedean field. -/
structure Classification : Prop where
  norm_root {l : Letter K} : l.Unramified → ‖l.root‖ = (resCard K : ℝ) ^ (-l.exp)
  root_inj {l l' : Letter K} : l.Unramified → l'.Unramified → l.root = l'.root → l = l'
  data {x : Irr K} : x.Spherical → Data x
  spherical {x : Irr K} : (∀ l ∈ x.support, l.Unramified) →
    (∀ s ∈ x.blocks, s.ht = 0) → x.Spherical
  prodAt {a b n : ℕ} (h : a + b = n) {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}
    (hπ : π.Irred) (hσ : σ.Irred) (hp : π.Spherical) (hs : σ.Spherical) :
    (BZ.prodAt h π σ).HasSatake ((Irr.ofRep π).satake + (Irr.ofRep σ).satake)
  spherical_toIrr {n : ℕ} (π : HilbDual (MGL n K)) : π.toIrr.Spherical ↔ π.Spherical
  satake_toIrr {n : ℕ} {π : HilbDual (MGL n K)} :
    π.Spherical → π.toIrr.satake = π.satake

/-- Spherical classification. -/
class Classify : Prop where
  results (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    Classification K

end Satake

open Satake

variable [Classify]

lemma BZ.Irr.Spherical.data {x : Irr K} (h : x.Spherical) : Data x :=
  (Classify.results K).data h

lemma SmRep.Spherical.hasSatake {π : SmRep (MGL n K)} (h : π.Spherical) (hir : π.Irred) :
    π.HasSatake (BZ.Irr.ofRep π).satake :=
  ((BZ.Irr.spherical_ofRep hir).mpr h).data.hasSatake.iso (BZ.Irr.isIso_ofRep hir)

lemma HilbDual.spherical_toIrr (π : HilbDual (MGL n K)) :
    π.toIrr.Spherical ↔ π.Spherical :=
  (Classify.results K).spherical_toIrr π

lemma HilbDual.Spherical.satake_toIrr {π : HilbDual (MGL n K)} (h : π.Spherical) :
    π.toIrr.satake = π.satake :=
  (Classify.results K).satake_toIrr h

end OAI.NumberTheory.Langlands
