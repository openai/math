module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Goods
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

/-!
# Width doses at a perch

Use the strict domain for the trolley, even when
the renewal service is available in a larger domain.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open Supply PIT Emission Cuisine Stereo

def Open {F} (b : Tide.Bay F) (q : Qty) : Prop :=
  b.Wide q ∧ ∀ c ∈ F, 0 < q c

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable [Serre.Available.{0}]
variable {M : Type}

def Perch.cart (h : Perch x U t.fx t.fy m) (σ : Tide.Strait t)
    (r : Recipe U (x.lamp m) M) (Ω : M) (l : Aglet I) : Trolley h M :=
  ⟨Open σ.left, Open σ.right, r, Ω, l⟩

def Perch.Ready [GeneralizedBooleanAlgebra M] (h : Perch x U t.fx t.fy m)
    (σ : Tide.Strait t) (r : Recipe U (x.lamp m) M) (Ω : M) (u : Qty) : Prop :=
  ∀ l, h.Moon l → l.width = u → (h.cart σ r Ω l).Safe

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
