module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber

/-! A charge through one aperture, purely in the wheel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT

variable {I : Type} {B : Machine I} {p : Lamps B}
variable {a b : Batch B.N}
variable [Serre.Available.{0}]

variable {A : Type}
variable {U : UFrame I} {d : WheelDial U p}

abbrev Vault.cutAt (v : Vault p) (U : UFrame I) (r : Receipts B a) (k : Bool) :
    Sb (wire U p a) :=
  (wheel U p).fuse.cut ((v k).claim r)

namespace Chest

variable [GeneralizedBooleanAlgebra A] {μ : A → ℝ}

abbrev map (x : Chest A d a) (y : Chest A d b) (f : Tape B a b) :=
  x.vault.map y.vault U f

def deltaMap (Ω : A) (j : ℚ) (x : Chest A d a) (y : Chest A d b) (f : Tape B a b) :
    Mor (x.delta Ω j) (y.delta Ω j) :=
  Mor.extendFamily (x.beta Ω j) (fun m => x.map y f ≫ₐ y.beta Ω j m)

abbrev Earns (x : Chest A d a) (y : Chest A d b) (f : Tape B a b) :=
  x.vault.Earns y.vault U f

structure Ready (x : Chest A d a) (μ : A → ℝ) (j : ℚ) : Prop extends x.Live where
  prism_ready : x.prism.Ready μ j

open Filter

/-- Charge deadline at one aperture to a table of annual vaults. -/
structure Charged (x : Chest A d a) (c : Clock) {Ω : A}
    (s : Scope μ Ω) (j : ℚ) (v : (t : s.R.T) → s.R.M t → Vault p) : Prop
    extends x.Ready μ j where
  deadlines : ∃ H ≥ 0, ∀ᶠ t in s.R.U.f, ∀ m (r : Receipts B a), Receipts.Valid U r →
    let hi := (v t m).cutAt U r false
    let lo := (v t m).cutAt U r true
    lo ≤ hi ∧ x.cabin.Horn c j (s.cell m) t.1 H hi lo

/-- A single panel of high cuts (upper porch). -/
abbrev Panel {Ω : A} (s : Scope μ Ω) (p : Lamps B) (U : UFrame I) (a : Batch B.N) :=
  (t : s.R.T) → s.R.M t → Sb (wire U p a)

def Hooks (x : Chest A d a) (c : Clock) {Ω : A} (s : Scope μ Ω)
    (j : ℚ) (H : Panel s p U a) : Prop :=
  ∀ᶠ t in s.R.U.f, ∀ m, x.cabin.icon.pull (H t m) ⊓ x.prism.m =
    x.prism.leaf c j (s.cell m) t.1 0

end Chest

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
