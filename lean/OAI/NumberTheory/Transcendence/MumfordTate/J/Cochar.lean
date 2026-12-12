module

public import OAI.NumberTheory.Transcendence.Groups.WeightedBasis

/-! # Cocharacters given by weights and a basis -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups

/-- Data presenting a cocharacter, as a pair of weights and a basis matrix.
Equality of cocharacters need not imply equality of these data. -/
abbrev Cochar (n R : Type*) [DecidableEq n] [Fintype n] [CommRing R] :=
  (n → ℤ) × GL n R

namespace Cochar

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def hom (μ : Cochar n R) : Rˣ →* GL n R := weightedBasisHom μ.1 μ.2

def map (f : R →+* S) (μ : Cochar n R) : Cochar n S :=
  (μ.1, GeneralLinearGroup.map f μ.2)

def conj (g : GL n R) (μ : Cochar n R) : Cochar n R :=
  (μ.1, g * μ.2)

abbrev base (S : Type*) [CommRing S] [Algebra R S] (μ : Cochar n R) : Cochar n S :=
  μ.map (algebraMap R S)

lemma map_hom (f : R →+* S) (μ : Cochar n R) (x : Rˣ) :
    GeneralLinearGroup.map f (μ.hom x) =
      (μ.map f).hom (Units.map f.toMonoidHom x) :=
  map_weightedBasisHom ..

lemma conj_hom (g : GL n R) (μ : Cochar n R) (x : Rˣ) :
    (μ.conj g).hom x = g * μ.hom x * g⁻¹ :=
  weightedBasisHom_mul ..


lemma map_map (f : R →+* S) (g : S →+* T) (μ : Cochar n R) :
    (μ.map f).map g = μ.map (g.comp f) := rfl

@[simp]
lemma map_id (μ : Cochar n R) : μ.map (RingHom.id _) = μ := rfl

lemma map_conj (f : R →+* S) (g : GL n R) (μ : Cochar n R) :
    (μ.conj g).map f = (μ.map f).conj (GeneralLinearGroup.map f g) :=
  Prod.ext rfl (map_mul _ _ _)

@[simp]
lemma conj_one (μ : Cochar n R) : μ.conj 1 = μ :=
  Prod.ext rfl (one_mul _)

lemma conj_mul (g h : GL n R) (μ : Cochar n R) :
    μ.conj (g * h) = (μ.conj h).conj g :=
  Prod.ext rfl (mul_assoc _ _ _)

end Cochar

end OAI.NumberTheory.Transcendence.MumfordTate.J
