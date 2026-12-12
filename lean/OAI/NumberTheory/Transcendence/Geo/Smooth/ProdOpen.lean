module

public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLocus

/-! # Products and boundary complements
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

open Set

universe u
variable {S : Scheme.{u}} {X Y Z W : SFT S}

variable {ι κ : Type*} (D : ι → Y.X.IdealSheafData) (E : κ → W.X.IdealSheafData)

def prodDivisor : ι ⊕ κ → (Y.prod W).X.IdealSheafData :=
  Sum.elim (fun i => (D i).comap (fst _ _).hom) (fun i => (E i).comap (snd _ _).hom)

variable {D E}

lemma prodDivisor_snc (hD : Y.π.SNC D) (hE : W.π.SNC E) :
    (Y.prod W).π.SNC (prodDivisor D E) := by
  rw [← (fst Y W).over]
  exact (hE.baseChange (prod_pb _ _).flip).comp hD

lemma prodDivisor_range {f : X ⟶ Y} {g : Z ⟶ W}
    (hf : ∀ y, y ∈ range f.hom ↔ ∀ i, y ∉ (D i).support)
    (hg : ∀ y, y ∈ range g.hom ↔ ∀ i, y ∉ (E i).support)
    (y) :
    y ∈ range (prodMap f g).hom ↔ ∀ i, y ∉ (prodDivisor D E i).support := by
  rw [range_prodMap, mem_inter_iff, mem_preimage, mem_preimage, hf, hg]
  simp [prodDivisor]
  rfl

end AlgebraicGeometry.SFT
