module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Semistable

/-!
# Potential semistability theorem & related node statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Arith.Local Matrix Filter

/-- A de Rham representation of the absolute Galois group of a
finite extension of ℚp is potentially semistable. -/
def PotentialMonodromy : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    {n : Type} [DecidableEq n] [Fintype n]
    {H : Subgroup (GQp p)} (_ : IsOpen (H : Set (GQp p)))
    (ρ : H →* GL n ℚ_[p]),
    Continuous ρ → BTrivial ⊤ ρ →
    ∃ K : Subgroup (GQp p), ∃ h : K ≤ H, IsOpen (K : Set (GQp p)) ∧
      BTrivial (BS p) (fun g => ρ (Subgroup.inclusion h g))

-- Auxiliary nodes.

variable {p : ℕ} [Fact p.Prime]

def enlarge (B : Subalgebra ℚ_[p] (BD p)) : Subalgebra ℚ_[p] (BD p) :=
  B ⊔ (IsScalarTower.toAlgHom ℚ_[p] (Qpbar p) (BD p)).range

/-- If the q-th powers of two dual families are integrally
crystalline, then at large p, the families themselves are crystalline
and have jet-integral entries (after multiplying by t). -/
def IntegralEnhancement : Prop :=
  ∀ N q L : ℕ, 0 < q → ∀ᶠ p : ℕ in atTop,
  ∀ [Fact p.Prime] {i : Type} [Fintype i] (e : Cyclo p (integers ℂ_[p]))
    (x y : i → BD p),
    (∀ j, x j ∈ enlarge (BC p)) →
    (∀ j, y j ∈ enlarge (BC p)) →
    ∑ j, x j * y j = BD.t e ^ N →
    (∀ j, x j ^ q ∈ ACBD p) →
    (∀ j, y j ^ q ∈ ACBD p) →
    (∀ j k, x j * y k ∈ ACBD p) →
    ∀ j, x j ∈ BC p ∧ BD.t e * x j ∈ BD.jetInt p L

def BCFixed : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x : Qpbar p) (a b : BD p),
    a ∈ BC p → b ∈ BC p → b ≠ 0 →
    algebraMap (Qpbar p) _ x * b = a → x ∈ unram p

variable (p) in
def KummerLaw (e : Cyclo p (integers ℂ_[p])) (r : PRoots p) (κ : GQp p → ℤ_[p]) : Prop :=
  ∀ g n, galInt g (r.z n) =
    e.z n ^ (PadicInt.toZModPow n (κ g)).val * r.z n

def BSGen : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : Cyclo p (integers ℂ_[p])),
    ∃ (r : PRoots p) (κ : GQp p → ℤ_[p]) (x : BD p),
      KummerLaw p e r κ ∧ Continuous κ ∧
      x ∈ BS p ∧ x ∈ BD.fil p 1 ∧
      (∀ g, BD.act g x = x + algebraMap ℤ_[p] _ (κ g) * BD.t e) ∧
      x ∉ (IntermediateField.adjoin ℚ_[p] (BC p : Set (BD p)))

end OAI.NumberTheory.Transcendence.Deep
