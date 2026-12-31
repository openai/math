module

public import OAI.NumberTheory.Langlands.LatticeModifications.Market
public import OAI.NumberTheory.Langlands.LatticeModifications.Legend
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounty

/-! # Raw epoch purse -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Mirror Supply Custodian Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Spark

variable {M : Type*} {σ : Type} {Z : Finset ℕ}

section Year

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {z : Badge → ℕ} {g : Gear} {b : Book g.N Badge}
  (k : Spark S D z g b)
  (t : Terrain l y) (q : Fuel)

def acct (A : Badges) (site : t.poses A → M) : Account g M (b.v A) where
  amb := k.amb.v A
  send := k.send A
  stall := k.stall t q A site

def purse (L : Legend l y Z σ) (A : Badges) : Account g L.O.S (b.v A) :=
  k.acct t q A L.loc

variable {k q} {mask A : Badges}

lemma Good.unit (h : k.Good q mask) (e : A ⊆ mask) (site : t.poses A → M) :
    (k.stall t q A site).unit = t.bounty q z A := by
  simp only [stall, Terrain.bounty, h.factor A e]

end Year

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)} {z : I → Badge → ℕ} {g : I → Gear}
  {b : ∀ i, Book (g i).N Badge}
  (k : ∀ i, Spark S (D i) (z i) (g i) (b i))
  (U : UFrame I)
  (T : I → Terrain l y) (q : Fuel)

def reg (A : Badges) (site : ∀ i, (T i).poses A → M) :
    Register U g M (fun i => (b i).v A) :=
  ⟨fun i => (k i).acct (T i) q A (site i)⟩

def wallet (L : Legend l y Z σ) : Wallet U g L.O.S b :=
  fun A => ⟨fun i => (k i).purse (T i) q L A⟩

variable {k U T q} {mask A B E : Badges}

lemma reg_bounty (site : ∀ i, (T i).poses A → M)
    (s : ∀ᶠ i in U.f, (k i).Good q mask) (e : A ⊆ mask) :
    (reg k U T q A site).money.unit =ᶠ[U.f] (fun i => (T i).bounty q (z i) A) := by
  filter_upwards [s] with i hi
  change 1 * ((k i).stall (T i) q A (site i)).unit = _
  rw [one_mul, hi.unit _ e]

lemma wallet_bounty (L : Legend l y Z σ)
    (s : ∀ᶠ i in U.f, (k i).Good q mask) (e : A ⊆ mask) :
    (wallet k U T q L A).money.unit =ᶠ[U.f] (fun i => (T i).bounty q (z i) A) :=
  reg_bounty (fun _ => L.loc) s e

lemma reg_blend {N : Type*} {O : Type*}
    (site : ∀ i, (T i).poses A → M)
    (site' : ∀ i, (T i).poses B → N)
    (site'' : ∀ i, (T i).poses E → O)
    (s : ∀ᶠ i in U.f, (k i).Good q E) (h : CatWords A B E)
    (e : A.slots ⊆ E.slots) (e' : B.slots ⊆ E.slots)
    (J : M → N → O → Prop)
    (j : ∀ᶠ i in U.f, ∀ v : (T i).poses E,
      J (site i (v.restrict e)) (site' i (v.restrict e')) (site'' i v)) :
    (reg k U T q A site).BlendAt (reg k U T q B site') (reg k U T q E site'')
      (fun i => (b i).mul A B E) (fun i => (k i).amb.mul A B E) J where
  square := s.mono fun _ v => v.square h (Finset.Subset.refl _)
  blend := blendAt site site' site'' s h e e' J j

lemma wallet_blend (T : I → Terrain l y) (L : Legend l y Z σ)
    (s : ∀ᶠ i in U.f, (k i).Good q E) (h : CatWords A B E)
    (e : A.slots = E.slots) (e' : B.slots = E.slots) :
    (wallet k U T q L A).Blend (wallet k U T q L B) (wallet k U T q L E)
      (fun i => (b i).mul A B E) (fun i => (k i).amb.mul A B E) where
  square := s.mono fun _ v => v.square h (Finset.Subset.refl _)
  blend := blend (fun _ => L.loc) s h e e'

end Spark
end OAI.NumberTheory.Langlands.LatticeModifications
