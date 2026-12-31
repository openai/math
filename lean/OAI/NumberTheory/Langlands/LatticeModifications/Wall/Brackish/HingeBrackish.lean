module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.TraceBill
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.AG.GD.Pixel

/-! # Rate on an integrable subspace -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish

@[expose] public noncomputable section

open AG Space _root_.CategoryTheory MeasureTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S}

/-- Possibly infinite finitely additive charge on clopens (other values ignored). -/
structure Brine (D : Setting R) where
  val : Set D.Stone → ENNReal
  empty : val ∅ = 0
  union {s t} : IsClopen s → IsClopen t → Disjoint s t → val (s ∪ t) = val s + val t
  invariant (j : R.JAll) {s} : IsClopen s → val ((MulOpposite.op j • ·) ⁻¹' s) = val s

def Extends (ω : Brine D) (ν : D.Trace) : Prop :=
  ∀ s, IsClopen s → ω.val s ≠ ⊤ → ν.amount s = (ω.val s).toReal

/-- Event finiteness on all marked points of the given screen support. -/
def Mild (ω : Brine D) (r : Reading D O) (P : Set O.sp.Pt) : Prop :=
  ∀ (b : Badge S (baseAlg R.k)) (x : O.sp (baseAlg R.k)), point x ⊥ ∈ P →
    ω.val {d | r.lands b d = x} ≠ ⊤

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
structure Scoped [NeZero O.level] (r : Reading D O) (P : O.spAct.gd.Pixel) (ν : D.Trace)
    (μ : Cup.Degree P.gd (S.overhead O.level)) : Prop where
  valid : μ.Valid
  screen {X : Space R.k} {H : GD X} {f : X ⟶ P.space} (hx : Cup.Stage P.gd H f)
    (hd : DimLE X (S.overhead O.level))
    {ι : Type} [Fintype ι] {b : ι → Badge S (baseAlg R.k)} (h : Orchard b O.level)
    (hc : Set.range (ptMap (f ≫ P.inc ≫ O.spBase)) ⊆ ⋃ i, (b i).canopy O.level)
    (z) :
    μ.cup.app H f [] z =
      ∑ i, ν (r.wingSample (b i) (f ≫ P.inc) z) / R.Haar.real (b i).stabilizer

class BrineAPI (S : Shape R) : Prop where
  rates {D : Setting R} (ω : Brine D) : ∃ ν, Extends ω ν ∧
    ∀ {O : Layer S} [NeZero O.level], O.Valid → ∀ (r : Reading D O) (P : O.spAct.gd.Pixel),
      Mild ω r P.set → ∃ μ, Scoped r P ν μ

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brackish
