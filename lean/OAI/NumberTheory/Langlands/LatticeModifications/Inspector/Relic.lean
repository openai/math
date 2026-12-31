module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cased

/-!
# All box spots are on a fixed tier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector


open Filter
open scoped Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} (U : UFrame I) (r : Station I l y) {A : Badges}
  [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [∀ i, LengthComplete (C i)]
  (c : Capsule C (r.poses A))

/-- The actual areas used in a lease's box arithmetic are on one fixed tier.
As usual the atoms (here entire capsules) are read yearwise along the design. -/
def Caged (L : Lease c) :=
  ∃ n, ∀ᶠ i in U.f,
    ∀ (v : Viewport U) (d : ℝ), 0 < d → ∀ x, ⟨i,x⟩ ∈ L.field v d → r.Allows A n i x

lemma caged {j} {f : Fleck r.v j} (h : f.Cased U) (hj : A.slots = {j}) :
    Caged U r c (r.lease A f c) := by
  obtain ⟨n,h⟩ := r.allows_spot h hj
  exact ⟨n, h.mono fun i hi v _ hd => hi _ (mul_pos (v.width_pos i) hd)⟩

variable {U r c} {L : Lease c}

lemma Caged.sky (h : Caged U r c L) : ∃ n, ∀ (v : Viewport U) d, 0 < d →
    L.sky v d ⊆ U.sees {x | r.Allows A n x.1 x.2} := by
  obtain ⟨n,h⟩ := h
  exact ⟨n, fun v _ hd => U.sees_subset_iff.mpr (h.mono fun _ h => h v _ hd)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
