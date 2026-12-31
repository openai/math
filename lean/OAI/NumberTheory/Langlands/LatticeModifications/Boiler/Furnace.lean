module

public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Manometer
public import OAI.NumberTheory.Langlands.LatticeModifications.Fired
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Studio

/-!
# Furnace input

One positive epoch, with an inventory and speed order. Every group of
slots is handled by an orchard (geometry of earnings), powered Gig
(in particular a paging mechanism giving corners for capacity; also
handles insertion directly with uniform room), and trusted wallet
(earnings and pairing at the Epoch scale).

Uniformity parameters are in `Manometer`; calibration takes a menu of
tolerances per dimension, also uniform.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open CategoryTheory.Langlands

open Filter Supply Vacuum Kiln Dust Custodian
open Mirror (Gear)
open Pillar (Orchard)
open scoped Ac

/-- Allowed words for a sector. -/
structure Allowed (B : Badges) (Z : Finset ℕ) (A : Badges) : Prop where
  sub : A ⊆ B
  ne : A.Nonempty
  slots : A.slots = Z

section geometry

variable {σ : Type} (P : Orchard σ) (x : Badges → σ → ℝ)
variable (M : Manometer) (d : ℕ) (H : Shelf) (v : Volume)
variable (Z : Finset ℕ)

/-- Heat bounds are needed only on the active shelf. -/
def Carries (deep : Prop) : Prop :=
  ∀ R δ η, 0 < R → 0 < δ → 0 < η →
    ∀ X Y, H.Multi X → H.Multi Y → Disjoint X Y →
    UpTo R (X ∪ Y) → Fat δ Y ∨ Balanced Y →
    ∃ (f : P.Fee) (C : ℝ), 1 ≤ C ∧ P.Live (x Y) f ∧
      P.weak (C • x Y - x X) (C • f) ∧
      (∀ s, f s ≤ η) ∧ (deep ∨ f = 0) ∧
      P.gross (x Y) * C ^ P.dim ≤ M.upper R δ η ∧
      (Fat δ Y → M.lower R δ η ≤ P.gross (x Y))

def Ray (s : ℕ) (L : Face) : Prop :=
  ∃ y, P.Live y 0 ∧ P.gross y ∈ Set.Icc M.gem (M.ceiling 1) ∧
    (∀ a, 0 < a → curve v s L a = P.gross y * a ^ d) ∧
    ∀ A, H.Unary s A →
      (∀ a, 0 < a → Vacuum.width A = ray L a → x A = a • y) ∧
      (∀ R, 0 < R → Vacuum.width A ≤ ray L R → P.weak ((R+1) • y - x A) 0)

local notation "ok" => Allowed H.inventory Z

/-- Geometry of one sector. -/
structure Fits (deep : Prop) : Prop where
  mixable : P.native.Mixable
  free : P.Free
  dim : P.dim = d * Z.card
  card : Z.card ≤ M.slots
  linear (A B) (m : ℕ) : ok A → ok B → B.width = m • A.width → x B = m • x A
  bound {R} : 0 < R → ∀ A, ok A → UpTo R A → P.gross (x A) ≤ M.ceiling R
  unary {s} : Z = {s} → ∀ A, H.Unary s A →
    P.gross (x A) = v s (Vacuum.width A)
  ray {s} : Z = {s} → s ∈ H.active.slots →
    ∀ L : Face, L ⊆ H.inventory.face → L.slots = {s} → Ray P x M d H v s L
  carries : Z = H.active.slots → Carries P x M H deep

variable {P x M d H v Z} {N : Manometer}

theorem Fits.mono {deep} (h : Fits P x M d H v Z deep) (le : M ≤ N) :
    Fits P x N d H v Z deep :=
  have k := Manometer.to_of_le le
  { h with
    card := h.card.trans k.slots
    bound hr A oa u := (h.bound hr A oa u).trans (k.ceiling _)
    ray := by
      intro s e es L hl hl'
      obtain ⟨y,a,b,c,d⟩ := h.ray e es L hl hl'
      exact ⟨y,a,⟨k.gem.trans b.1,b.2.trans (k.ceiling _)⟩,c,d⟩
    carries := by
      intro hZ R δ η a b c X Y hx hy d e f
      obtain ⟨r,t,s,z,w,v,u,g,l⟩ := h.carries hZ R δ η a b c X Y hx hy d e f
      exact ⟨r,t,s,z,w,v,u,g.trans (k.upper ..),fun hf =>
        (k.lower ..).trans (l hf)⟩
  }

end geometry

abbrev Guides := ℕ → Set Crystal.Tolerance

def Tuned (T : Guides) := ∀ j, Crystal.Tunes (T j)

/-! The furnace may use one ambient box-office context (station, packed
constructor) across all slot sectors. -/

section

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} {g : I → Gear}
  {b : Books g}
variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}

variable (M : Manometer) (T : Guides) (d : ℕ) (H : Shelf) (vol : Volume)
variable (rate : I → RateCard)
variable (O : BoxOffice C r v)

section
variable (Z : Finset ℕ) {σ : Type} (P : Orchard σ) (x : Badges → σ → ℝ)
variable (W : Wallet U g P.S b) (pic : O.Still P.S)

local notation "ok" => Allowed H.inventory Z

structure Sector : Prop where
  fits : Fits P x M d H vol Z (∀ᶠ i in U.f, 1 ≤ (g i).c.W)
  meter {A} : ok A → (W A).money.unit =ᶠ[U.f] (fun i => (rate i).unit A)
  trusted : ∃ L t, W.Trusted P L t x ok H.Lags
  peg : Fintype.card (S.Pegboard Z) = P.dim
  broadcast : Broadcast O W Z ok pic
  concerts : P.Heats ok x
    (fun q => O.Gig Z (T (Fintype.card (S.Pegboard Z))) ok 1 pic q (fun _ => True))

end

open scoped _root_.Topology in
structure Furnace (m : ∀ i, Mill (g i).N Badge) : Prop where
  year : ∀ᶠ i in U.f, Fired (g i) H.inventory (m i)
  width : ∃ w, 0 < w ∧ ∀ᶠ i in U.f, w ≤ (g i).c.W
  faster {a b : Badge} :
    a ∈ H.inventory → b ∈ H.inventory → a.slot = b.slot → H.slower a b →
      FasterChip U (r.x b) (fun i => r.micro i b) (r.x a) (fun i => r.micro i a)
  speed {a b : Badge} :
    a ∈ H.inventory → b ∈ H.inventory → a.slot = b.slot → H.slower a b →
      Tendsto (fun i => (rate i).rate a / (rate i).rate b) U.f (𝓝 0)
  sector (Z) : Z ⊆ H.inventory.slots → Z.Nonempty →
    ∃ (σ : Type) (P : Orchard σ) (x : Badges → σ → ℝ)
      (W : Wallet U g P.S (fun i => (m i).b)) (pic : O.Still P.S),
      Sector M T d H vol rate O Z P x W pic

variable {M T d H vol rate O}

theorem Furnace.mono {m} (h : Furnace (g := g) M T d H vol rate O m) {N} (le : M ≤ N) :
    Furnace N T d H vol rate O m :=
  { h with
    sector := by
      intro Z a b
      obtain ⟨_, _, _, _, _, c⟩ := h.sector Z a b
      exact ⟨_, _, _, _, _, {c with fits := c.fits.mono le}⟩
  }

end

/-- Uniform behavior of the furnace, across epochs. -/
structure Ignites (M : Manometer) (T : Guides) (d : ℕ) (δ : Dial) : Prop where
  size : δ.size = d+1
  fires [Serre.Available.{0}]
    {I : Type} {U : UFrame I} {g : I → Gear}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
      [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
      [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
      [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
      [∀ i, Subsingleton (Eval (C i))]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape} {r : Station I l y} {v : Viewport U}
    {M' : Manometer} {H : Shelf} {vol : Volume} {rate : I → RateCard}
    {O : BoxOffice C r v} {m : ∀ i, Mill (g i).N Badge} :
    M' ≤ M → Furnace M' T d H vol rate O m →
    Steam U H δ rate g m vol ∧
    Fire.Ashes U H d rate (fun i => (g i).c.counter) (fun i => (m i).b)

class FurnaceKit : Prop where
  ignite (M : Manometer) (T : Guides) (d : ℕ) :
    Tuned T → 0 < d → ∃ δ, Ignites M T d δ

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
