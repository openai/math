module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Fiscal
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend.Patch
public import OAI.NumberTheory.Langlands.LatticeModifications.Spark.Purse
import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceRetag

/-!
# Fall and winter

Fiscal and employment results on an epoch. These conditions per se
are on raw data, deliberately not including Morning, pressure,
Pack sales, or geometric hypotheses. They can be read as low-level
conclusions.

* `Solvent`: arbitrary site has scalar revenue on coupons.
* `Results`: exact income at patch openings; if additionally
  plugged in (parameter here), trusted Wallet on the full shelves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Spark
open Custodian Filter Mirror

structure Listed (mask : Badges) (Z : Finset ℕ) (A : Badges) : Prop where
  sub : A ⊆ mask
  ne : A.Nonempty
  slots : A.slots = Z

structure Equipped {g : Gear} (s : Shelf g.c) : Prop extends Stock s where
  sal {X} (E : g.c.Cut X) : s.sal E

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S (D i) (z i) (g i) (b i))
  (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
  (q : Fuel) (mask : Badges) (P : Legend.Patch l)

def Solvent : Prop :=
  ∀ {A : Badges}, A ⊆ mask → A.Nonempty →
    (reg k U T q A (fun _ _ => ())).Fiscal (t.sched.harvest A)

structure Results (plugged : Prop) (d : Finset ℕ → ℝ → ℝ) : Prop where
  solvent : Solvent k U T t q mask
  income {Z σ} (L : Legend l y Z σ) : P.OpenAt L t.venue →
    ∀ {A}, Listed mask Z A → (wallet k U T q L A).crate.Fiscal L.O (L.width t A)
  hires : plugged → ∀ s : Shelves g, (∀ᶠ i in U.f, Equipped (s i)) →
    ∀ {Z σ} (L : Legend l y Z σ), P.OpenAt L t.venue →
      (wallet k U T q L).Trusted L.O s (d Z) (L.width t)
        (Listed mask Z) (Terrain.Behind U z)

variable {k U T t q mask P} {A : Badges}

lemma Solvent.reg_fiscal (h : Solvent k U T t q mask)
    (e : A ⊆ mask) (a : A.Nonempty)
    {M : Type*} (site : ∀ i, (T i).poses A → M) :
    (reg k U T q A site).Fiscal (t.sched.harvest A) :=
  Register.Fiscal.retag (p := reg k U T q A (fun _ _ => ())) site (h e a)

lemma Solvent.fiscal (h : Solvent k U T t q mask)
    {Z σ} (L : Legend l y Z σ) (hl : L.Honest) (ha : Listed mask Z A) :
    (wallet k U T q L A).Fiscal (L.O.gross (L.width t A)) := by
  rw [hl.harvest t ha.slots]
  exact h.reg_fiscal ha.sub ha.ne (fun _ => L.loc)

end OAI.NumberTheory.Langlands.LatticeModifications.Spark
