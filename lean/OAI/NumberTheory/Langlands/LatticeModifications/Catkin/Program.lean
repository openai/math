module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Tiara
public import OAI.NumberTheory.Langlands.LatticeModifications.Slate
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Firing
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Ribbon

/-!
# A transfer program for linked pairs

Static choices to force a gain from a roast.
Uses a paired Pie meter in physical currency unit ρ.
`RawPass` is the oracle needed from geometry to redeem the raw offers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

variable {L : Patch l}

structure Program (h : L.Fit) (K : Type*) where
  /-- Fraction left out of the guaranteed budget. -/
  a : ℝ
  g₀ : Offset S.n F
  G : Set (AutoSpace S.n F)
  Y : Set (l.RootDay L.q.shape)
  /-- Anchoring rate. -/
  γ : ℝ
  /-- Synchronization threshold. -/
  t : ℝ
  /-- Contact depth rate. -/
  reach : ℝ
  /-- Selling up to this multiple of the contact depth. -/
  j : ℝ
  κ : ℝ
  step : ℝ
  b : ℕ
  D : ℕ
  L₀ : ℝ
  K₀ : ℝ
  ranking : h.tiara.marks.Ranking b
  J : K → Type
  [fin : ∀ k, Fintype (J k)]
  o (k) : J k → h.tiara.Order b

attribute [instance] Program.fin

namespace Program

variable {h : L.Fit} {K : Type*} (M : Program h K)

structure Good : Prop where
  fraction : M.a ∈ Set.Ioo 0 1
  compact : IsCompact M.G
  finite : M.Y.Finite
  γ : 0 < M.γ
  synch : 0 < M.t
  reach : 0 < M.reach
  j : 0 < M.j
  κ : 0 < M.κ
  step : 0 < M.step
  yearly (F₀) : YearlyPies (h.tiara.Issues l M.ranking M.D M.L₀ M.K₀ F₀ {M.g₀})
  regular (k i) : ∃ B > 0, (M.o k i).Regular p M.D M.L₀ B
  spend (k e) :
    ∑ i, (M.o k i).dose * (M.o k i).use e < (1-M.a)*L.till e.1

def depth (ρ : ℝ) := M.reach * ρ

def height (ρ : ℝ) := M.j * M.depth ρ

def after (j : l.J) (x : AutoSpace S.n F) : AutoSpace S.n F :=
  letI := l.action
  MulOpposite.op (j⁻¹) • x

structure Reads (ρ add : ℝ) (balance : K → ℝ) (v : Bank K)
    (y : Bool → l.RootDay L.q.shape) : Prop where
  top : v.top + add ≤ M.height ρ
  coupon (hs : Bool → MGL S.n (Adele F)) (offset : hs true = hs false * Offset.adel M.g₀) :
    ∃ X : Bool → l.Plate L.q.shape false, (∀ z, (X z).h = hs z) ∧
      (∀ z, (l.dawn _).Presents (X z) (y z)) ∧
      ∀ k, ∃ exact bill,
        Tiara.Read M.D M.K₀ (M.o k) M.ranking ρ (fun d => X (L.lane d)) exact bill ∧
        v.share add k - balance k ≤ ρ * bill ∧
        (¬ (v.tip k).Flat →
          exact = true ∧ 0 ≤ bill ∧ v.share add k - balance k = ρ * bill)

structure Located (Ω : Set (Offset S.n F)) (ρ : ℝ)
    (d : Bool → AutoSpace S.n F) (y : Bool → l.RootDay L.q.shape) : Prop where
  base : d false ∈ M.G
  blur : ∃ g ∈ Ω, l.geometry.Blur (d true) (l.geometry.shift (d false) g)
  contact : (l.dawn _).Contact L.w (M.depth ρ) (y false) (y true)
  anchor (i) : ∃ z ∈ M.Y, Synch (M.γ * ρ) z (y i)

/-- Every active offer can be gauged to a location, with supporting
coupon prices. Balance and markup are in physical units. -/
def RawPass (Ω : Set (Offset S.n F)) (ρ add : ℝ) (B : Slate L K) : Prop :=
  ∃ balance, (∀ k, 0 ≤ balance k) ∧
    ∀ x d, (B x d).Active →
      ∃ (j : Bool → l.J), ∃ y, (∀ i, Synch M.t (l.dayShift (j i) (x i)) (y i)) ∧
        M.Located Ω ρ (fun i => after (j i) (d i)) y ∧
        M.Reads ρ add balance (B x d) y

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
