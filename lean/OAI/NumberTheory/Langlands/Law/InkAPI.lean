module

public import OAI.NumberTheory.Langlands.Law.Ink.Defs
public import OAI.NumberTheory.Langlands.ActionA.Measured
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

public import OAI.NumberTheory.Langlands.Transverse.Balance

/-!
# Stamps testing rank

A stamp is placed on a letter pencil to request a specified rank. The Ink
recipe adds two dummy letters for each request index. It works under base
change on coefficients; most visibly, each formula is made up of additive
combinations, compositions, and whiskering on the right by an object of A.

Club hypothesis allows passage to larger module categories while arranging
isomorphisms and splittings, with no closure under taking limits.

The main lemma here is InkAPI.stamps. Given strong universal transverse
projections in coefficient category A and sizes in range, choose stamps.
They are independent of letter data, wider coefficients, tolerance δ,
and club category. The stamp setting alone already gives the converse
direction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law
open scoped Ac

variable {A : Ac.{0}}

/-- Four copies. -/
abbrev quad (Y : A) := bip Y (bip Y (bip Y Y))

/-- Extended alphabet (κ is the set of request labels). -/
abbrev Dots (ι κ : Type) := ι ⊕ κ × Bool

variable {ι κ : Type}

/-- The imprint of a dummy. It makes the block
`(x₁,x₂,x₃) ↦ (x₂ + g x₃, x₁, g' x₁)`.
The false/true letter plays g/g'. -/
def dummy (Y : A) (t : κ) (i : Option (Dots ι κ)) : Mor (quad Y) (quad Y) :=
  bip.snd ≫ₐ
    (by
      classical
      exact match i with
      | none =>
        bip.snd ≫ₐ bip.fst ≫ₐ bip.inl + bip.fst ≫ₐ bip.inl ≫ₐ bip.inr
      | some (.inr (s, false)) =>
        if t = s then bip.snd ≫ₐ bip.snd ≫ₐ bip.inl else 0
      | some (.inr (s, true)) =>
        if t = s then bip.fst ≫ₐ bip.inr ≫ₐ bip.inr else 0
      | _ => 0) ≫ₐ bip.inr

variable [Tensor A]

structure Stamp (Y : A) where
  C : A
  e : Mor (quad Y ⊗ₒ C) (quad Y ⊗ₒ C)
  idem : e ≫ₐ e = e

variable {Y : A} {K : Ac.{0}} [Tensor K]

/-- The stamped object. -/
abbrev Stamp.Z (s : Stamp Y) := quad Y ⊗ₒ s.C

/-- Original coefficients padded with zeros on added letters. -/
def padded {K : Ac.{0}} {X : K} (a : Option ι → Mor X X) :
    Option (Dots ι κ) → Mor X X
  | none => a none
  | some (.inl i) => a (some i)
  | _ => 0

/-- The coefficients before amplification by C. -/
def plate (j : TFun A K) (a : Option ι → Mor (j Y) (j Y))
    (t : κ) (i : Option (Dots ι κ)) : Mor (j (quad Y)) (j (quad Y)) :=
  j.map bip.fst ≫ₐ padded a i ≫ₐ j.map bip.inl + j.map (dummy Y t i)

/-- Rule assigning an Ink certificate to the t-th test. -/
def Stamp.ink (s : Stamp Y) (j : TFun A K)
    (a : Option ι → Mor (j Y) (j Y)) (t : κ) : Ink (Dots ι κ) (j s.Z) where
  b i := (j.mul _ _).inv ≫ₐ (plate j a t i ▷ₐ j s.C) ≫ₐ (j.mul _ _).hom
  e := j.map s.e
  idem := by rw [← j.map_seq, s.idem]

/-- The rank settings to test target r. -/
structure Stamp.Setting [Abel A] [Measured A] (s : Stamp Y) (r : ℝ) : Prop where
  length : len A s.C = 1
  rank : (len A).rk s.e = r + 2 * len A Y

end OAI.NumberTheory.Langlands.Law

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]

structure Bench (K : Ac.{0}) [Tensor K] [Abel K] [Measured K] where
  H : Ac.{0}
  [abel : Abel H]
  [measured : Measured H]
  S : ActionA H K
  coherent : S.Coherent
  meas : S.IsMeasured

attribute [instance] Bench.abel Bench.measured

/-- Extension. -/
structure BExt (P Q : Bench K) extends ActionA.ModFun P.S Q.S where
  scales : toAF.Scales 1

instance {P Q : Bench K} : CoeFun (BExt P Q) (fun _ => P.H → Q.H) := ⟨fun b => b.obj⟩

structure Club (p : Bench K → Prop) : Prop where
  split : ∀ {P}, p P → ∀ {X Y : P.H} {m : Mor X Y}, m.Monic →
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (r : Mor (b Y) (b X)), b.map m ≫ₐ r = aid _
  iso : ∀ {P}, p P → ∀ {X Y : P.H}, len P.H X = len P.H Y →
    ∃ Q, p Q ∧ ∃ b : BExt P Q, Nonempty (IsoA (b X) (b Y))

end OAI.NumberTheory.Langlands.Law

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {κ : Type} (Y : κ → A) (r : κ → ℝ)

/-- Stamps available for simultaneous compression. -/
def Ink.Press (s : ∀ t, Stamp (Y t)) [Fintype κ] : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] [Abel K] [Measured K] [TensorMeasured K]
    (j : TFun A K) (_ : j.toAF.Scales 1)
    {ι : Type} [Fintype ι]
    (a : ∀ t, Option ι → Mor (j (Y t)) (j (Y t)))
    {p : Bench K → Prop} (_ : Club p) {P} (_ : p P)
    {X : P.H} (x : ι → Mor X X),
    (∀ t, (len P.H).rk (eval P.S x (a t)) = len P.H X * r t) →
    ∀ δ : ℝ, 0 < δ →
      ∃ Q, p Q ∧ ∃ (b : BExt P Q) (z : Dots ι κ → Mor (b X) (b X)),
        (∀ i, z (.inl i) = b.map (x i)) ∧
        (∀ t, ((s t).ink j (a t) t).Near Q.S.toBiAF z δ)

class InkAPI : Prop where
  stamps {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
      (h : Transverse.Strong (len A))
      {κ : Type} [Fintype κ] (Y : κ → A) (r : κ → ℝ)
      (hn : ∀ t, 0 ≤ r t) (hu : ∀ t, r t ≤ len A (Y t)) :
    ∃ s : ∀ t, Stamp (Y t), (∀ t, (s t).Setting (r t)) ∧ Ink.Press Y r s
  read {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
      {Y : A} {s : Stamp Y} {r : ℝ} (hs : s.Setting r)
      {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
      {j : TFun A K} (hj : j.toAF.Scales 1)
      {H : Ac.{0}} [Abel H] [Measured H] {S : ActionA H K} (hm : S.IsMeasured)
      {ι κ : Type} [Fintype ι] [Fintype κ]
      (a : Option ι → Mor (j Y) (j Y)) (t : κ)
      {X : H} (z : Dots ι κ → Mor X X) :
    (len H).rk ((s.ink j a t).B S z) - (len H).rk ((s.ink j a t).E S X) =
      (len H).rk (Ink.eval S (fun i => z (.inl i)) a) - len H X * r

end OAI.NumberTheory.Langlands.Law
