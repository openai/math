module

public import OAI.NumberTheory.Langlands.GeoOne
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty.Patrol
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.Imprint

/-!
# Wallet weights at Scope (P5 vertical descent)

Syntax for issuing simultaneous numerical invoices on an actual pose.
`Mint` requests a weight given by finitely many coins; `Gap` specifies
the allowed discrepancy across a given mask.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

abbrev maproll [HaveLocale] :
    letI := (l.setting Unit).action; l.Weight ≃L[ℂ] (l.setting Unit).plaques.weights :=
  letI := l.action; l.geometry_OK.oneWeight

def Bank (w : l.Weight) :=
  ∀ j, j ∈ J.unit _ _ _ _ → l.weightRep j w = w

abbrev Till (U : Set (AutoSpace S.n F)) :=
  letI := l.action; Gold.Duty.mat l.geometry (J.unit _ _ _ _) U

variable [HaveLocale]

def chip (U : Set (AutoSpace S.n F)) (h : l.Till U) : l.Weight :=
  letI := l.action
  l.labels.chip ((l.geometry_OK.matches.small U).mpr h.1)

def Mint (u : l.Weight) :=
  ∃ (n : ℕ) (m : Fin n → _) (h : ∀ i, l.Till (m i)) (r : Fin n → ℂ),
    u = ∑ i, r i • l.chip (m i) (h i)

def Gap (u v : l.Weight) (Ω : Set (Offset S.n F)) (δ : ℝ) : Prop :=
  ∀ z : l.Imprint Ω, ‖u.val (z.leg false ()) - v.val (z.leg true ())‖ ≤ δ

def Confined (w : l.Weight) (U : Set (AutoSpace S.n F)) : Prop :=
  ∀ d, d ∉ U → w.val d = 0

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
