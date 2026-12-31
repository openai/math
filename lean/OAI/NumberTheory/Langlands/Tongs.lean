module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Twin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Charter
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorVault
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Issuer

/-!
# Bare issuances, relative to external tray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace LatticeModifications.Costume

open scoped Ac
open Supply

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}
variable (x : Costume E S) (a : S.Record) {A : Tokens}

def issueAt (T : Tray) (v : Spigot (E.currency T A)) : (x.gear a).Mover A :=
  (v.map x.wire.toSTFun).post (x.billAt a T A)

@[simp] lemma issueAt_self (v : Spigot (E.currency a.tray A)) :
    x.issueAt a a.tray v = x.issue a v := by simp [issueAt, issue]

variable {T : Tray}

lemma mint_at (e : a.tray = T) (u : (x.gear a).Mover A) :
    x.mint a A u ↔ A.Plain ∧ ∃ v, v.Rotor E.rank ∧ x.issueAt a T v = u := by
  subst T
  simp [mint]

lemma issuer_at (e : a.tray = T) (A) :
    (x.issuer a).coin A = x.issueAt a T (E.src _) := by
  subst T
  exact (x.issueAt_self ..).symm

end LatticeModifications.Costume

namespace ArithmeticShtukas.Timbral
open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {g : Foundry B S}
variable {t : Timbral m} {s : g.Shop} {x : Host l y}

namespace Twin

variable (r : t.Twin s x) (w : Height)

structure Exact : Prop where
  charter : m.toPodium.Charter s
  soundD : r.d.Sound
  soundA (j) : (r.n j).Sound
  trayD : r.d.tray = r.T
  trayA (j) : (r.n j).tray = r.T

abbrev castD (_ : t.Twin s x) := t.costume s x
abbrev castA := m.costume r.polished s

variable {r}

lemma Exact.readyD (e : r.Exact) : r.castD.Ready :=
  ((t.charter _ e.charter).key _).shiny.toReady

lemma Exact.readyA (e : r.Exact) : r.castA.Ready :=
  (e.charter.key _).shiny.toReady

end Twin
end ArithmeticShtukas.Timbral
end OAI.NumberTheory.Langlands
