module
public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.Bundle

/-! # Delta-data package -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac}

/-- An object together with potential mask contributions out of V. -/
structure DeltaData (M : Type*) (V : C) where
  obj : C
  β : M → Mor V obj

variable {M : Type*}

def DeltaData.map {D : Ac} {V : C} (D₀ : DeltaData M V) (F : AF C D) :
    DeltaData M (F V) :=
  ⟨F D₀.obj, fun a => F.map (D₀.β a)⟩

instance (V : C) : Nonempty (DeltaData M V) :=
  ⟨⟨V,fun _ => 0⟩⟩

variable [Abel C] [Measured C] [GeneralizedBooleanAlgebra M]

def collect {V : C} (Ω : M) (K : M → Sb V) : DeltaData M V :=
  Classical.epsilon fun d => ∃ μ, Assembly Ω K μ d.β

variable [Tau C] {V X : FB C}

/-- Assembly at every window, with mass determined by width. -/
def BundleAssembly (Ω : M) (K : ∀ d, M → Sb (win d V)) (μ : M → ℝ)
    (b : M → Mor V X) : Prop :=
  ∀ d, Assembly Ω (K d) (fun i => max d 0 * μ i) (fun i => (win d).map (b i))

def collectBundle (Ω : M) (K : ∀ d, M → Sb (win d V)) : DeltaData M V :=
  Classical.epsilon fun d => ∃ μ, BundleAssembly Ω K μ d.β

end OAI.NumberTheory.Langlands.LatticeModifications
