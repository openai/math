module

public import OAI.NumberTheory.Langlands.LatticeModifications.AnchorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cleared

/-!
# Weakly issued cuts

We can print from cleared leases, not requiring strong delivery.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open scoped Ac

namespace Lease

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
variable {sites : I → Type} {c : Capsule C sites}

/-- Output of the point service, for a fleck in either slot:
box recovery and order cuts `u`. -/
structure Offers (L : Lease c) (U : UFrame I) (j : ℝ)
    (u : ℝ → ∀ i, Sb (gen _ (c.bundle i))) : Prop where
  valid : c.Valid U
  cleared : L.Cleared valid j
  jet {a : ℝ} : a ∈ Set.Ioo 0 j → L.job.JetCert U a (u a)

lemma Issues.offers {L : Lease c} {U : UFrame I} {j u} (s : L.Issues U j u) :
    L.Offers U j u :=
  ⟨s.valid,s.settled.cleared,s.jet⟩

end Lease

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

namespace Anchor

variable {a : S.QuakeShape}

namespace Printer
open Filter

variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}
variable (P : Printer b g r X Y)

variable [Serre.Available.{0}]

structure Offers (U : UFrame I) : Prop where
  same : ∀ᶠ i in U.f, b.Same (r.v i)
  left (f : Fleck r.v b.x) :
    f.FirstLight U b.root → f.blot.w = b.w → (g.lease r X f).Offers U b.j (P.x f)
  right (f : Fleck r.v b.z) :
    f.FirstLight U b.root → f.blot.w = b.w → (g.lease r Y f).Offers U b.j (P.z f)

variable {P} {U : UFrame I} {p₀ : Portico S} {c : b.Centers r.v}

lemma Offers.x (s : P.Offers U) (read : b.Reads p₀) (near : b.Nears U c) :
    (g.lease r X (b.left p₀ c)).Offers U b.j (P.x (b.left p₀ c)) :=
  s.left _ (read.left near) rfl

lemma Offers.z (s : P.Offers U) (read : b.Reads p₀) (near : b.Nears U c) :
    (g.lease r Y (b.right p₀ c)).Offers U b.j (P.z (b.right p₀ c)) :=
  s.right _ (read.right s.same near) rfl

lemma Issues.offers (s : P.Issues U) : P.Offers U :=
  ⟨s.same, fun f h w => (s.left f h w).offers, fun f h w => (s.right f h w).offers⟩

end Printer
end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
