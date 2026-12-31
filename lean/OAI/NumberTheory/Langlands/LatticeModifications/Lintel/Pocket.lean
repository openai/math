module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Tax
public import OAI.NumberTheory.Langlands.AG.Cup.Stroke
public import OAI.NumberTheory.Langlands.AG.EulerAt
public import OAI.NumberTheory.Langlands.AG.ECy

/-!
# Slice diagrams
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open Wall AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S}
  [NeZero O.level] {M : Farm O} {x : S.atlas O.level (baseAlg R.k)}

/-- A k-point as morphism. -/
def here {k : Type} [Field k] {X : Space k} (x : X (baseAlg k)) :
    pt k ⟶ X :=
  (ptIso k).hom ≫ ofPoint x

/-- Meadow origin. -/
def earth (G : Ground) (ι) : pt G.k ⟶ G.meadow ι :=
  here (fun _ => 0)

/--
An étale neighborhood `E` in the layer, its raw-coordinate map
`localize` landing in the comb, and the through-site slice `T`
cut by Wing coordinates.
-/
structure Pocket (O : Layer S) [NeZero O.level]
    {x : S.atlas O.level (baseAlg R.k)} (c : Comb x) where
  E : Space R.k
  layer : E ⟶ O.space
  localize : E ⟶ c.X
  T : Space R.k
  cut : T ⟶ E
  site : T (baseAlg R.k)

namespace Pocket

variable {c : Comb x} (p : Pocket O c)

def W : p.E ⟶ R.meadow (S.Wing O.level) := p.localize ≫ c.W

def aim : p.T ⟶ R.line ×ₛ R.meadow S.Rung :=
  p.cut ≫ p.localize ≫ c.aim

def base : p.T ⟶ O.space := p.cut ≫ p.layer

structure Fit (y : O.space (baseAlg R.k)) : Prop where
  chart : PQPChart p.layer
  localizes : p.localize ≫ c.inc = p.layer ≫ O.forget
  tChart : PQPChart p.aim
  cuts : IsPullback (toPt p.T) p.cut (earth _ _) p.W
  at_comb : p.localize.app (p.cut.app p.site) = c.site
  at_layer : p.base.app p.site = y
  unique : IsPullback (𝟙 _) (here p.site) (prod.lift R.origin (earth _ _)) p.aim

end Pocket

variable {c : Comb x} {p : Pocket O c} {f : M.space ⟶ O.space}

/-- Pull back the farm to the étale chart, then to the cut, then
to the site. -/
structure Booth (M : Farm O) (p : Pocket O c) where
  U : Space R.k
  showM : U ⟶ M.space
  chart : U ⟶ p.E
  P : Space R.k
  cut : P ⟶ U
  proj : P ⟶ p.T
  F : Space R.k
  site : F ⟶ P
  spec : F ⟶ M.special.space

namespace Booth
variable (B : Booth M p)

def table : B.P ⟶ M.space := B.cut ≫ B.showM
def aim : B.P ⟶ R.line ×ₛ R.meadow S.Rung := B.proj ≫ p.aim
def time : B.P ⟶ R.line := B.table ≫ M.t

structure Fit (f : M.space ⟶ O.space) : Prop where
  ambient : IsPullback B.showM B.chart f p.layer
  square : IsPullback B.cut B.proj B.chart p.cut
  wing : IsPullback (toPt B.P) B.cut (earth _ _) (B.chart ≫ p.W)
  at_site : IsPullback (toPt B.F) B.site (here p.site) B.proj
  comm : B.spec ≫ M.spIncl = B.site ≫ B.table

lemma Fit.pb (h : B.Fit f) :
    IsPullback B.table B.proj f p.base :=
  h.square.paste_horiz h.ambient

/-- Special dimension bound after slicing. -/
def Short (d : ℤ) : Prop :=
  DimLE (pb B.time R.origin) d

/-- Vertical stroke supported over site on this slice. -/
def Localized (D : Cup.Stroke M.gd) : Prop :=
  ptMap B.table ⁻¹' D.zeros ⊆ Set.range (ptMap B.site)

def bill : M.special.gd.lineR →ₗ[ℝ] Fee B.F :=
  (send B.spec).comp (RealCoeff.map (EPic.forget _))


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def stamp (D : Cup.Stroke M.gd) : Op B.site :=
  eulerAt (D.s.pull B.table) B.site

/-- Gysin at meadow origin. -/
def notch (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    (ι) : Op (earth R.toGround ι) :=
  (R.meadowOp _).divide (Subsingleton.elim ..) (Op.unit _)

variable {B}

def Fit.slice [ChartChow R.k] [Good B.U] (h : B.Fit f)
    {n} (θ : ECy M.space n) : CH B.P :=
  (notch R _).act h.wing (ECy.eval B.showM θ)

def charge [ChernAPI R.k] (B : Booth M p) [Good B.P] [Good B.F]
    (D : Cup.Stroke M.gd) (ls : List M.special.gd.lineR)
    (z : CH B.P) : ℝ :=
  tax (ls.map B.bill) ((B.stamp D).eval z)

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
