module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.Plaques.WeightAction

/-!
# Geometry in the marking convention

A bundle so that abstract results don't need implementation dependencies
for Haar calibration and the local dictionary.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MGL

class HaveLocale : Prop extends J.HaveValid where
  t2 (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] : T2Space (AutoSpace n F)
  borel (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n] : BorelSpace (AutoSpace n F)
  ok {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) :
    letI := l.action; l.geometry.OK
  homeo {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p) :
    IsHomeomorph l.localize
  unit {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)
    (j : l.J) : l.localize j ∈ AtPrime.maxK S.n F p ↔ j ∈ J.unit _ _ _ _
  guild {F : Type} [Field F] [NumberField F] (S : FieldSetup F) : S.Guild
  donor (n : ℕ) (F : Type) [Field F] [NumberField F] (p : Nat.Primes)
    (b : ℕ) (h : ¬ p.val ∣ b) (g : AtPrime n F p) (hg : g ∈ AtPrime.maxK n F p) :
    insertPrime g ∈ levelK n F b
  free {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)
    (d) (j : l.J) (h : logDet (insertPrime (l.localize j)) = 1) (v) :
    letI := l.action; l.geometry.view d (1,j,v) = d → j = 1

lemma FieldSetup.guild {F : Type} [Field F] [NumberField F]
    (S : FieldSetup F) [HaveLocale] : S.Guild := HaveLocale.guild _

attribute [instance] HaveLocale.t2 HaveLocale.borel

namespace FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable (l : S.Scope p) [HaveLocale]

lemma geometry_OK : letI := l.action; l.geometry.OK := HaveLocale.ok l

lemma localize_homeo : IsHomeomorph l.localize := HaveLocale.homeo l

lemma localize_mem (j : l.J) :
    l.localize j ∈ AtPrime.maxK S.n F p ↔ j ∈ J.unit _ _ _ _ :=
  HaveLocale.unit l j

lemma free_det (d) (j : l.J) (h : logDet (insertPrime (l.localize j)) = 1) (v) :
    letI := l.action; l.geometry.view d (1,j,v) = d → j = 1 :=
  HaveLocale.free l d j h v

include l in
lemma b_good : PrimeOK S.b p := S.guild.prime _ l.level

lemma insert_mem (j : l.J) (hj : j ∈ J.unit _ _ _ _) :
    insertPrime (l.localize j) ∈ S.b :=
  l.b_good.insert ((l.localize_mem j).mpr hj)

example : LocallyCompactSpace (AutoSpace S.n F) := by infer_instance
example : SecondCountableTopology (AutoSpace S.n F) := by infer_instance
example : LocallyCompactSpace (Offset S.n F) := by infer_instance
example : LocallyCompactSpace l.J := by infer_instance

end FieldSetup.Scope

end OAI.NumberTheory.Langlands.LatticeModifications

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable (l : S.Scope p)

/- Install the action via `letI := l.action` at the call site.
Here these pieces can be used without installing the action. -/

abbrev labels :=
  letI := l.action; l.geometry.plaques

abbrev Weight : Type :=
  letI := l.action; ↥(l.labels.weights)

abbrev weightRep : l.J →* Module.End ℂ l.Weight :=
  letI := l.action; l.labels.rep

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
