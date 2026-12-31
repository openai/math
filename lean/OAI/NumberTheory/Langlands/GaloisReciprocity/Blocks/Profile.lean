module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Canvas.Pieces
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks.Labels
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.AwayAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.PureElement

/-! Targets: g-compact and g-haar. For g-blocks (enlargement)
see its own files. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Blocks

open Filter Topology

open WeightMonodromy.Joint LAG

variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
variable [PeriodRings]

namespace Canvas

variable {G K : Type} [Group G] [Coord ℂ G] [Group K]
variable (c : Canvas F G K)

/-- Unramified tuple (explicitly over every upstairs place as well). -/
def Clear (s : Set (FinPlace F)) : Prop :=
  ∀ (l : NFLevel F) (v : FinPlace l.K), v.restrict l.emb.base ∈ s →
    ∀ g ∈ AbsGal.inertia _, c.r (l.emb.galMap (v.loc.galMap g)) = 1

/-- Normalized arithmetic Frobenius element (canonical prolongation). -/
def fro (v : FinPlace F) : G :=
  c.w (rootInv (q := v.q) (by exact_mod_cast lt_trans zero_lt_one v.one_lt_q)) *
    c.r v.aFrob

/-- Algebraic lift Y of X, homogeneous of degree b.
Its Γ representation, after carrying back by ι,
is simple geometric of that weight. -/
structure Packaging (s : Set (FinPlace F)) (X : FRep ℂ K) (b : ℤ) (Y : FRep ℂ G) : Prop where
  alg : Y.Algebraic
  iso : X.Iso (Y.comp c.i)
  deg : c.Degree Y b
  simple : (c.source ι Y).Simple
  geom : (c.source ι Y).Geometric
  weight : (c.source ι Y).arithWeight = b
  unram : ∀ v ∈ s, (c.source ι Y).UnramifiedAt v

variable [RegularGroup ℂ G] [Affine ℂ G] [TopologicalSpace K]

structure Profile (s : Set (FinPlace F)) : Prop where
  w_reg : Regular ℂ c.w
  central : ∀ z g, Commute (c.w z) g
  clear : c.Clear s
  k_surj : Function.Surjective (piece.comp c.i)
  component (x : K) : piece (c.i x) = 1 ↔ x ∈ connectedComponent (1 : K)
  r_surj : Function.Surjective (piece.comp c.r)
  r_open : ∀ᶠ g in 𝓝 (1 : AbsGal F), piece (c.r g) = 1
  field (R : Subgroup (Pieces G)) : ∃ l, c.FieldFor R l
  lift (R : Subgroup (Pieces G)) (l : NFLevel F) (e : c.FieldFor R l)
      (X : FRep ℂ (c.KZone R)) : X.Simple → X.IsContinuous →
      ∃ (b : ℤ), ∀ (n : ℤ), ∃ Y, (zone e).Packaging ι
        {v | v.restrict l.emb.base ∈ s} X (b + 2 * n) Y

variable [IsTopologicalGroup K] [CompactSpace K]

structure Reflection (s : Set (FinPlace F)) : Prop where
  norm (v) : v ∈ s → c.N (c.fro v) = 1
  connected (v : FinPlace F) (z : AbsGal F) (k : K) :
    Represents c.i piece c.r (c.fro v) z k ↔
      ∃ a : G, piece a = 1 ∧ c.N a = 1 ∧
        MulAut.conj a (MulAut.conj (c.r z) (c.fro v)) = c.i k
  haar (l : NFLevel F) (hf : c.FieldFor ⊥ l)
      (s' : Set (FinPlace F)) (hs : s' ∈ cofinite) (hs' : s' ⊆ s) :
      letI := borel K
      letI : BorelSpace K := ⟨rfl⟩
      HaarResult c.i piece c.r l.emb (PNT.ideals F) s' c.fro

end Canvas

open scoped EndTopology

variable {I : Type} {ι} {X : I → FRep (QpBar p) (AbsGal F)}
variable (hc : Centered (compared ι X) (weights X) none)
variable (K : Subgroup (G1 (compared ι X) none))

/-- Canvas for P7's normalized tuple. -/
def palette : Canvas F (G (compared ι X)) K where
  w := hc.cochar
  i := (G1 _ none).subtype.comp K.subtype
  r := rep _
  N := ν _ none

variable [Finite I]

/-- Conclusions g-compact and g-haar.
Use with P7 JointNormalization for centering, weights,
existence K, etc.; Centered.factors gives central factorization. -/
structure Spectrum (hk : MaximalCompact K) : Prop where
  profile : (palette hc K).Profile ι (commonGood X)
  simple (j : Option I) :
    ((block (compared ι X) j).comp (palette hc K).i).Simple
  connected (g : G1 (compared ι X) none) :
    piece g = 1 ↔ piece g.val = 1
  reflection :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
    (palette hc K).Reflection (commonGood X)

/-- Target under natural setup. -/
def Spectra : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {I : Type} [Finite I] (ι : QpBar p ≃+* ℂ) (X : I → FRep (QpBar p) (AbsGal F)),
    (∀ i, (X i).Geometric) → (∀ i, (X i).Simple) →
    ∀ (hc : Centered (compared ι X) (weights X) none) K hk, Spectrum hc K hk
