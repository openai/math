module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Gala
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier

/-!
# Slot coin factorization through a word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

def Cast.purse (r : Station I l y) (c : Cast Z) (i) :=
  ∏ k, stake r (c.lead k) i

omit [GenericKit] [VelocityKit] in
lemma Cast.purse_single (r : Station I l y) (c : Cast {k}) (i) :
    c.purse r i = stake r (c.lead (one k)) i := by
  unfold purse
  exact Fintype.prod_unique _

namespace Role

variable {X : Role U r}

omit [GenericKit] [VelocityKit] in
lemma Dress.purse_pos {N : Stand r.v Z} {c : Cast Z} (d : X.Dress N c) (i) :
    0 < c.purse r i := Finset.prod_pos fun k _ => (d.pace k).stake_pos _

variable [U.CI] [Serre.Available.{u}] (pier : Pier.{u} f l) (b : Audio f C P v)
include pier

lemma takings (visit : X.Visit N) (pace : Tempo r U N X.A a) :
    Tendsto (fun i => X.buck b i / (X.aerial b).unit i / stake r a i) U.f (𝓝 X.rate) := by
  obtain ⟨_, sel⟩ := pearls X 0 pier.gems visit.active
  have g := (sel b).some.stake visit.slots pace
  simpa [factor, buck] using g

set_option backward.isDefEq.respectTransparency.types false in
lemma Dress.revenue {N : Stand r.v Z} {c : Cast Z} (d : X.Dress N c) (nz : Z.Nonempty) :
    Tendsto (fun i => X.buck b i / (X.aerial b).unit i / c.purse r i) U.f (𝓝 X.rate) := by
  have single {k} {X : Role U r} {N : Stand r.v {k}} {c : Cast {k}} (d : X.Dress N c) :

      Tendsto (fun i => X.buck b i / (X.aerial b).unit i / c.purse r i) U.f (𝓝 X.rate) := by
    simpa only [c.purse_single] using takings pier b d.visit (d.pace (one k))
  induction Z using Finset.strongInductionOn generalizing X with
  | _ Z ih =>
    obtain ⟨k, hk, e⟩ := X.first_exists d.slots nz
    rcases (Z.erase k).eq_empty_or_nonempty with g|g
    · obtain rfl : Z = {k} := by rw [← Finset.insert_erase hk, g]; rfl
      exact single d
    let m := X.start d.slots k hk e
    have l := single (d.left m)
    have r := ih m.R (Finset.erase_ssubset hk) (d.right m) g
    rw [m.c.rate m.apart]
    refine (l.mul r).congr (fun i => ?_)
    have mult := (m.c.pairing b m.apart).unit i
    rw [m.c.buck, mult, Cast.purse, Cast.purse, Cast.purse,
      proj_prod (fun j => stake _ (c.lead j) i) m.lmem m.rmem m.eq m.dis, mul_div_mul_comm,
      mul_div_mul_comm]
    rfl

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
