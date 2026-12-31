module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CenterSensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Cape
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.WordDim
public import OAI.NumberTheory.Langlands.AG.EStamp.Part

/-!
# The glimpse required for a bare center

Cost formulas carried all the way to the two wings. First with
abstract creation and trace witnesses, later specialized geometrically.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Mint Node MvPolynomial

variable {R : Roster} {q : Eon} {S : Shape R} {r : ℕ}

def Shape.glimmerLine (S : Shape R) : S.Panel → ELine (S.gd 1)
  | ⟨i, .inl j⟩ => (S.panelLine ⟨i, .inl j⟩).dual
  | ⟨i, .inr j⟩ => S.panelLine ⟨i, .inr j⟩

variable [ReelBase R]

def Eon.Valid.facet (h : q.Valid S r) (i : R.I) (j : S.Panel) :
    ELine (h.node i Unit).gd :=
  (S.glimmerLine j).pull ((h.reed i Unit).focus_equivariant (show 1 ≤ q.l from NeZero.pos q.l)).map

def Lug.facet {l} (Z : Lug S l) (h : q.Valid S r) (i : R.I) (k : l ≤ q.l)
    (j : S.Panel) : ELine (Z.node h i k Unit).gd :=
  (h.facet i j).pull (Z.view h i k Unit).map


def Lug.prism {l} (Z : Lug S l) (h : q.Valid S 0) (i : R.I) (k : l ≤ q.l)
    (d : EStamp (Z.node h i k Unit).gd) : Option S.Panel → ELine (Z.node h i k Unit).gd
  | some j => Z.facet h i k j
  | none => d.L

namespace Shape.Center

variable (c : S.Center)

abbrev TintPoly := MvPolynomial c.profile.Leg ℚ

abbrev Garnish := c.profile.Aux → ℕ

def fringeDefect (p : c.TintPoly) (e : c.Garnish) : MvPolynomial (Option S.Panel) ℚ :=
  c.a.defect (c.lining (X ∘ some)) (-X none) * rename some (c.tensor p e)

variable {c}

namespace Latch

variable {T : Trait S} {n : ℕ+} (L : c.Latch T n)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ReelLegend R]

/-- Bare trace readout, in prescribed degrees. -/
def Sight (h : q.Valid S r) (k : L.level ≤ q.l)
    (witness : Postmark R.p R.k R.n R.σ r → S.Scroll c.i r → c.TintPoly → Prop) : Prop :=
  ∃ v : L.Sensor h k,
    ∀ z x p (i : ℕ), x.HasDegree ((i : ℤ) - wordDim c.profile.word) → witness z x p →
    p.IsHomogeneous i → ∀ e,
      (L.Qnode h k).Paint (v.zone z) (i + ∑ t, e t)
        ((L.Qview h k).pull (h.legend c.i e x))
        (L.cloak.Q.facet h c.i k) (c.tensor p e)


section
variable (h : q.Valid S 0) (k : L.level ≤ q.l)

/-- Part used over the cap. -/
structure Cut where
  d : EStamp (L.Ynode h k).gd
  part : (L.cloak.seam h c.i k Unit).Part d
  supp : d.supp = ptMap (L.cloak.qHom.twist (h.reed c.i Unit) k) '' (L.Qnode h k).cap

variable {L h k}

def Cut.sunny (B : L.Cut h k) : EStamp (L.Snode h k).gd :=
  B.d.pull (L.cloak.sHom.twist_equivariant (h.reed c.i Unit) k).map

def Cut.quirky (B : L.Cut h k) : EStamp (L.Qnode h k).gd :=
  B.d.pull (L.cloak.qHom.twist_equivariant (h.reed c.i Unit) k).map

structure Cut.Shows (B : L.Cut h k) (x : S.Scroll c.i 0) (p : c.TintPoly) (e : c.Garnish)
    (j : ℕ) : Prop where
  hit : (L.Qnode h k).Paint (L.Qnode h k).cap j
    ((L.Qview h k).pull (h.legend c.i e x))
    (L.cloak.Q.facet h c.i k) ((c.cape p e).normal X 0)
  miss : (L.Qnode h k).Print (L.Qnode h k).capᶜ j
    ((L.Qview h k).pull (h.legend c.i e x))
    B.quirky (L.cloak.Q.prism h c.i k B.quirky) (c.fringeDefect p e)
  strict : (L.Snode h k).Print Set.univ j
    ((L.Sview h k).pull (h.legend c.i e x))
    B.sunny (L.cloak.S.prism h c.i k B.sunny) (c.fringeDefect p e)

end

def Exhibit (h : q.Valid S 0) (k : L.level ≤ q.l)
    (order : c.TintPoly → S.Scroll c.i 0) : Prop :=
  ∃ B : L.Cut h k, ∀ p e j, (p = 0 ∨ ∃ i : ℕ, p.IsHomogeneous i ∧
    j = c.a.dim + i + ∑ t, e t) → B.Shows (order p) p e j

structure Glimpse
    (witness : ∀ {radius}, Postmark R.p R.k R.n R.σ radius → S.Scroll c.i radius →
      c.TintPoly → Prop)
    (order : c.TintPoly → S.Scroll c.i 0) : Prop where
  sight {r : ℕ} {q : Eon} (h : q.Valid S r) (k : L.level ≤ q.l) : L.Sight h k witness
  exhibit {q : Eon} (h : q.Valid S 0) (k : L.level ≤ q.l) : L.Exhibit h k order

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
