module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionSunrise

/-!
# Resizing preserves Sunrise; connected resize preserves Ignition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}
variable {x : Years K S} {b : U.Branch V} {y : Years K T}

variable [Serre.Available.{0}] {k : Shift x b y} {p : x.Buttons} {q : y.Buttons}
    {s : ℕ → ℕ} {F g : Face}
variable {β : TempoBand U} {γ : TempoBand V} {A : S.Patch} {B : T.Patch}
    {r : Face → ℝ}

omit [Serre.Available] in
theorem Years.Sunrise.resize (h : x.Sunrise β p s A F) (a : x.Layouts)
    (ha : ∀ᶠ i in U.f, (a i).Valid) : (x.resize a).Sunrise β p s A F where
  nonempty := h.nonempty
  flux := h.flux
  can := h.can
  age od _ m _ n c := (h.age od m n c).resize a ha

theorem Shift.Ignited.resize (h : k.Ignited p q)
    {a : x.Layouts} {c : y.Layouts} (t : k.Connects a c) :
    (k.resize a c).Ignited p q where
  stable := h.stable.resize t
  replicate := h.replicate
  wide := h.wide

theorem Shift.Lets.resize (h : k.Lets β γ A B F r)
    (a : x.Layouts) (c : y.Layouts) :
    (k.resize a c).Lets β γ A B F r :=
  ⟨h.passage, h.rate⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
