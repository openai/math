module

public import OAI.NumberTheory.Langlands.FRep.LocalHT
public import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
public import OAI.NumberTheory.Langlands.FRep.OpenKer
public import OAI.NumberTheory.Langlands.FRep.TensorGenerated.Defs
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs

/-!
# Interface: geometric representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands


open FRep

variable [PeriodRings]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]

local notation "Rep" => FRep (QpBar p) (AbsGal K)

variable (K p) in
class GeoLocalClosure : Prop where
  prod {X Y : Rep} : X.LocalGeometric → Y.LocalGeometric → (X.prod Y).LocalGeometric
  tensorGenerated {X Y : Rep} :
    X.LocalGeometric → X.TensorGenerated Y → Y.LocalGeometric
  localGeometric_tateLine (n : ℤ) : (tateLine K p n).LocalGeometric
  localGeometric_galRes_iff {X : Rep}
      {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      (f : ClosureHom K L) (hf : Isometry f.base) :
    (X.galRes f).LocalGeometric ↔ X.LocalGeometric
  map {X : Rep} (h : X.LocalGeometric) (σ : Gp p) :
    (X.map σ.toRingHom).LocalGeometric
  localGeometric {X : Rep} : X.OpenKer → X.LocalGeometric

variable (K p) in
class GeoLocalAPI : Prop extends GeoLocalClosure K p where
  iso_localHT {X Y : Rep} (e : X.Iso Y) : X.localHT = Y.localHT
  localHT_card {X : Rep} (h : X.LocalGeometric) (τ : PEmbedding p K) :
    (X.localHT τ).card = X.dim
  localHT_tensor {X Y : Rep} (h : X.LocalGeometric) (i : Y.LocalGeometric) (τ : PEmbedding p K) :
    (X.tensor Y).localHT τ = (X.localHT τ).bind fun x => (Y.localHT τ).map (x + ·)
  localHT_dual {X : Rep} (h : X.LocalGeometric) (τ : PEmbedding p K) :
    X.dual.localHT τ = (X.localHT τ).map (-·)
  localHT {X Y Z : Rep} (e : X.SES Y Z) (h : Y.LocalGeometric) (τ : PEmbedding p K) :
    Y.localHT τ = X.localHT τ + Z.localHT τ
  localHT_exterior {X : Rep} (h : X.LocalGeometric) (n : ℕ) (τ : PEmbedding p K) :
    (X.exterior n).localHT τ = ((X.localHT τ).powersetCard n).map Multiset.sum
  localHT_tateLine (n : ℤ) (τ : PEmbedding p K) :
    (tateLine K p n).localHT τ = {n}
  localHT_galRes {X : Rep} (h : X.LocalGeometric)
      {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
      (f : ClosureHom K L) (hf : Isometry f.base) (τ : PEmbedding p L) :
    (X.galRes f).localHT τ = X.localHT (τ.comp f.base hf)
  localHT_map {X : Rep} (h : X.LocalGeometric) (σ : Gp p) (τ : PEmbedding p K) :
    (X.map σ.toRingHom).localHT (τ.map σ) = X.localHT τ
  localHT_eq {X : Rep} (h : X.OpenKer) (τ : PEmbedding p K) :
    X.localHT τ = Multiset.replicate X.dim 0

namespace FRep

export GeoLocalClosure (localGeometric_tateLine localGeometric_galRes_iff)
export GeoLocalAPI (localHT_tateLine)

namespace LocalGeometric
export GeoLocalClosure (prod tensorGenerated map)
export GeoLocalAPI (localHT_card localHT_tensor localHT_dual localHT_exterior
  localHT_galRes localHT_map)
end LocalGeometric

lemma Iso.localHT [GeoLocalAPI K p] {X Y : Rep} (e : X.Iso Y) : X.localHT = Y.localHT :=
  GeoLocalAPI.iso_localHT e

namespace SES
export GeoLocalAPI (localHT)
end SES

namespace OpenKer
export GeoLocalClosure (localGeometric)
export GeoLocalAPI (localHT_eq)
end OpenKer

end FRep

/-- Interface for properties of geometric representations.
Like `PeriodRings`, instantiate via closure modules later. -/
class GeoAPI : Prop where
  loc (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] : GeoLocalAPI K p

attribute [instance] GeoAPI.loc

end OAI.NumberTheory.Langlands
