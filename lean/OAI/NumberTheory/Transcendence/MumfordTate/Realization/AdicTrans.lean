module

public import OAI.NumberTheory.Transcendence.Deep.Artin.Cross
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJGeomBETZ
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ModTrans

/-!
# Adic transport

Integral and rational counterparts of `modTrans`, with the reduction
relations. We also identify rational adic transport as the map giving
`etTrans` in bases.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Function Module

namespace OAI.NumberTheory.Transcendence.Cell

open MumfordTate Deep

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx

variable [ArtinKit] {k : Type} [Field k] (X : Cell (SchFT k)) {s t : k →+* ℂ}
variable (hs : LandsIn s qbar) (ht : LandsIn t qbar) {σ : GQ}
    (h : ∀ a, σ (hs.lift a) = ht.lift a)
variable (p : ℕ) [Fact p.Prime] (i : ℤ)

def geomBETIsoZ : X.HB (Sp.pt s) ℤ_[p] i ≃ₗ[ℤ_[p]] X.geomETZ hs.lift p i :=
  ((X.isCart_bc _).pullBEquiv _ i hs.pt_lift).trans ((X.bch _).BETIsoZ qbarPt p i)

def geomBETIso : X.HB (Sp.pt s) ℚ_[p] i ≃ₗ[ℚ_[p]] (X.bch (Sp.map hs.lift)).ET p i :=
  ((X.isCart_bc _).pullBEquiv _ i hs.pt_lift).trans ((X.bch _).BETIso qbarPt p i)

lemma geomBETIsoZ_apply (x) :
    X.geomBETIsoZ hs p i x =
      (X.bch _).BETIsoZ qbarPt p i ((X.bc _).pullB _ i hs.pt_lift x) := rfl

lemma geomBETIso_apply (x) :
    X.geomBETIso hs p i x =
      (X.bch _).BETIso qbarPt p i ((X.bc _).pullB _ i hs.pt_lift x) := rfl

attribute [irreducible] geomBETIsoZ geomBETIso

lemma geomBETIsoZ_castB (x) :
    X.geomBETIsoZ hs p i (X.castB (Sp.pt s) i ℤ ℤ_[p] x) = X.geomBETZ hs p i x := by
  rw [geomBETIsoZ_apply, ← coeffB_algebraMap, ← Along.coeffB_pullB, coeffB_algebraMap,
    BETIsoZ_castB]
  rfl

lemma geomBETIso_castB (x) :
    X.geomBETIso hs p i (X.castB (Sp.pt s) i ℚ ℚ_[p] x) = X.geomEtLift hs p i x := by
  rw [geomBETIso_apply, ← coeffB_algebraMap, ← Along.coeffB_pullB, coeffB_algebraMap,
    BETIso_castB]
  rfl

lemma geomBETIso_toRat (x) :
    X.geomBETIso hs p i (X.castB (Sp.pt s) i ℤ_[p] ℚ_[p] x) =
      ((X.bch (Sp.map hs.lift)).etTower p i).toRat (X.geomBETIsoZ hs p i x) := by
  rw [geomBETIso_apply, geomBETIsoZ_apply, ← coeffB_algebraMap, ← Along.coeffB_pullB,
    coeffB_algebraMap, BETIso_toRat]

lemma geomBETIsoZ_mod (x) (n : ℕ) :
    X.geomBETIsoZ hs p i x n =
      X.geomBETn hs (p^n) i (X.castB (Sp.pt s) i ℤ_[p] (ZMod (p^n)) x) := by
  rw [geomBETIsoZ_apply, geomBETn, LinearMap.comp_apply, ← coeffB_algebraMap,
    ← Along.coeffB_pullB, coeffB_algebraMap, ← EB_BETIsoZ, BETn_EB]

omit [ArtinKit] in
private lemma gal_iso (σ : GQ) : IsIso (Sp.map σ.toAlgHom.toRingHom) :=
  ⟨Sp.map (σ⁻¹).toAlgHom.toRingHom,
    by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.apply_symm_apply),
    by rw [← Sp.map_comp, ← Sp.map_id]; exact congrArg Sp.map (RingHom.ext σ.symm_apply_apply)⟩

open Classical in
/-- Galois transport on integral adic Betti cohomology. -/
def zpTrans (s t : k →+* ℂ) (σ : GQ) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    X.HB (Sp.pt s) ℤ_[p] i →ₗ[ℤ_[p]] X.HB (Sp.pt t) ℤ_[p] i :=
  if hs : LandsIn s qbar then
    if ht : LandsIn t qbar then
      if h : ∀ a, σ (hs.lift a) = ht.lift a then
        (X.geomBETIsoZ ht p i).symm ∘ₗ
          (X.geomAlong σ h).pullETZ p i ∘ₗ X.geomBETIsoZ hs p i
      else 0
    else 0
  else 0

open Classical in
/-- Galois transport on rational adic Betti cohomology. -/
def qpTrans (s t : k →+* ℂ) (σ : GQ) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    X.HB (Sp.pt s) ℚ_[p] i →ₗ[ℚ_[p]] X.HB (Sp.pt t) ℚ_[p] i :=
  if hs : LandsIn s qbar then
    if ht : LandsIn t qbar then
      if h : ∀ a, σ (hs.lift a) = ht.lift a then
        (X.geomBETIso ht p i).symm ∘ₗ
          (X.geomAlong σ h).pullET p i ∘ₗ X.geomBETIso hs p i
      else 0
    else 0
  else 0

lemma geomBETIsoZ_zpTrans (x) :
    X.geomBETIsoZ ht p i (X.zpTrans s t σ p i x) =
      (X.geomAlong σ h).pullETZ p i (X.geomBETIsoZ hs p i x) := by
  rw [zpTrans, dite_eq_left hs, dite_eq_left ht, dite_eq_left h]
  exact LinearEquiv.apply_symm_apply ..

include h in
lemma bijective_zpTrans : Bijective (X.zpTrans s t σ p i) := by
  have := gal_iso σ
  rw [zpTrans, dite_eq_left hs, dite_eq_left ht, dite_eq_left h]
  exact (X.geomBETIsoZ ht p i).symm.bijective.comp
    (((X.isCart_geomAlong σ h).bijective_pullETZ p i).comp
      (X.geomBETIsoZ hs p i).bijective)

lemma geomBETIso_qpTrans (x) :
    X.geomBETIso ht p i (X.qpTrans s t σ p i x) =
      (X.geomAlong σ h).pullET p i (X.geomBETIso hs p i x) := by
  rw [qpTrans, dite_eq_left hs, dite_eq_left ht, dite_eq_left h]
  exact LinearEquiv.apply_symm_apply ..

include h in
lemma bijective_qpTrans : Bijective (X.qpTrans s t σ p i) := by
  have := gal_iso σ
  rw [qpTrans, dite_eq_left hs, dite_eq_left ht, dite_eq_left h]
  exact (X.geomBETIso ht p i).symm.bijective.comp
    (((X.isCart_geomAlong σ h).bijective_pullET p i).comp
      (X.geomBETIso hs p i).bijective)

attribute [irreducible] zpTrans qpTrans

include h

lemma qpTrans_castB (x) :
    X.qpTrans s t σ p i (X.castB (Sp.pt s) i ℤ_[p] ℚ_[p] x) =
      X.castB (Sp.pt t) i ℤ_[p] ℚ_[p] (X.zpTrans s t σ p i x) := by
  apply (X.geomBETIso ht p i).injective
  rw [X.geomBETIso_qpTrans hs ht h, geomBETIso_toRat, geomBETIso_toRat,
    X.geomBETIsoZ_zpTrans hs ht h]
  exact ATower.Hom.rat_toRat ((X.geomAlong σ h).pullEtTower p i) _

lemma modTrans_castB (n : ℕ) (x) :
    X.modTrans s t σ (p^n) i (X.castB (Sp.pt s) i ℤ_[p] (ZMod (p^n)) x) =
      X.castB (Sp.pt t) i ℤ_[p] (ZMod (p^n)) (X.zpTrans s t σ p i x) := by
  apply (X.bijective_geomBETn ht (p^n) i).1
  rw [X.geomBETn_modTrans hs ht h, ← geomBETIsoZ_mod, ← geomBETIsoZ_mod,
    X.geomBETIsoZ_zpTrans hs ht h]
  rfl

lemma etTrans_eq_toMatrix {n : Type} [DecidableEq n] [Fintype n]
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (b' : Basis n ℚ (X.HB (Sp.pt t) ℚ i)) :
    (X.etTrans p σ b b').val = LinearMap.toMatrix
      (X.castBasis _ i ℚ ℚ_[p] b) (X.castBasis _ i ℚ ℚ_[p] b') (X.qpTrans s t σ p i) := by
  refine (X.expresses_etTrans p hs ht h b b').unique ?_
    (b'.formsBasis.map_bc (X.isBC_geomEtLift ht p i)).linearIndependent
  have := (Expresses.toMatrix (X.castBasis _ i ℚ ℚ_[p] b) (X.castBasis _ i ℚ ℚ_[p] b')
    (X.qpTrans s t σ p i)).map (X.geomBETIso ht p i).toLinearMap
  simpa only [LinearEquiv.coe_coe, X.geomBETIso_qpTrans hs ht h, castBasis_apply,
    geomBETIso_castB] using this

end OAI.NumberTheory.Transcendence.Cell
