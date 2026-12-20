module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Adeles
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open FinitePlaces Filter

variable (p : ℕ)

def geoInts : ((ℓ : AuxPrime p) → ℤ_[ℓ.num]) →+* GAdp p :=
  (GAdp.inclHom p).comp (Adp.ints p)

universe u v w

variable {p}

class AdelicDescent : Prop where
  free {p : ℕ}
      {M : AuxPrime p → Type u} [∀ ℓ, AddCommGroup (M ℓ)]
      [∀ ℓ, Module ℤ_[ℓ.num] (M ℓ)]
      {A : Type v} [AddCommGroup A] [Module (GAdp p) A]
      {f : (∀ ℓ, M ℓ) → A}
      (hf : IsBC (geoInts p) f)
      {ι : Type w} [Finite ι] (b : Module.Basis ι (GAdp p) A) :
    ∀ᶠ ℓ : AuxPrime p in cofinite, Nonempty (Module.Basis ι ℤ_[ℓ.num] (M ℓ))

  split {p : ℕ}
      {M : AuxPrime p → Type u} [∀ ℓ, AddCommGroup (M ℓ)]
      [∀ ℓ, Module ℤ_[ℓ.num] (M ℓ)]
      {A : Type v} [AddCommGroup A] [Module (GAdp p) A]
      {f : (∀ ℓ, M ℓ) → A}
      (hf : IsBC (geoInts p) f)
      {ι : Type w} [DecidableEq ι] [Finite ι] (x : ι → ∀ ℓ, M ℓ)
      (h : ∀ i : ι, ∃ d : Module.Dual (GAdp p) A,
        ∀ j : ι, d (f (x j)) = if i = j then 1 else 0) :
    ∀ᶠ ℓ : AuxPrime p in cofinite, ∀ i : ι, ∃ d : Module.Dual ℤ_[ℓ.num] (M ℓ),
      ∀ j : ι, d (x j ℓ) = if i = j then 1 else 0

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
