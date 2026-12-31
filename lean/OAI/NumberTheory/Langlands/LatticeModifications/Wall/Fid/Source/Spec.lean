module

public import OAI.NumberTheory.Langlands.AG.Rows
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source.Ambient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Mark
public import OAI.NumberTheory.Langlands.AG.RowsAPI

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source

open AG Space _root_.CategoryTheory

/-- Normalization by fundamental class on ordinary ambient. -/
structure Origin {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [Good (pt k)] (p : ℕ) {A B : Space k} (g : A ⟶ B) (d : ℕ) : Prop where
  perf : PerfectQP A
  pe : PerfectEquiv p g
  qp : QP B
  flat : BFlat (toPt B) d
  fundamental : ∃! z, BM.push g z = fundamental B

section

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}

/-- All irreducible components at t=0 occur. -/
structure Components (z : M.Crop) : Prop where
  dim (x : M.special.space.Pt) : IsMin x → HasDim x (O.fdim z.dim)
  index : ∃ e : z.ι ≃ irreducibleComponents M.special.space.Pt,
    ∀ i x, closure {x} = (e i).val ↔ ptMap M.spIncl x = (z.row i).center

/-- Order reading in terms of the local ratio to t. -/
structure OrderRatio (z : M.Crop) : Prop where
  exists_eq (i) (d : VDiv M.param) :
    ∃ (n : ℕ) (m : ℤ), 0 < n ∧ ∃ s : Set M.space.Pt,
      IsOpen s ∧ (z.row i).center ∈ s ∧
      VDiv.onSet s (n • d) = VDiv.onSet s (m • VDiv.scalar M.param)
  reads (i) (d : VDiv M.param) (n : ℕ) (m : ℤ)
    (s : Set M.space.Pt) (hs : IsOpen s) (hi : (z.row i).center ∈ s)
    (h : VDiv.onSet s (n • d) = VDiv.onSet s (m • VDiv.scalar M.param)) :
    (n : ℝ) * (z.row i).eval (RealCoeff.of d) = m

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChartChow R.k] [Good (pt R.k)] {P : Payload R.k}

/-- Coordinate map to the perfected ambient. -/
def coords (W : M.Skiff P) : M.space ⟶ ambient S O.level P.space :=
  W.coords ≫ chart S O.level P.space

/-- Read the input normalization through the specified ordinary ambient. -/
structure Via (W : M.Skiff P) {Q : Space R.k} (g : P.space ⟶ Q) : Prop where
  chart : OpenImm (chart S O.level P.space)
  charts {U : Space R.k} (u : U ⟶ M.space) :
    PQPChart u → Set.range (ptMap u) ⊆ M.param.sec.zeroSetᶜ →
      PQPChart (u ≫ coords W)

  dim_eq : (dim S O.level P.dim : ℤ) = O.fdim (S.dim + P.dim) + 1
  origin : Origin R.p (model S O.level g) (dim S O.level P.dim)
  formula (z) (hz : BM.push (model S O.level g) z = AG.fundamental _) (θ) :
    Oriented W θ ↔
    ∀ {U : Space R.k} (u : U ⟶ M.space),
      PQPChart u → Set.range (ptMap u) ⊆ M.param.sec.zeroSetᶜ →
      ECy.eval u θ = etPull (u ≫ coords W) z

variable {l : ℕ}

/-- Horizontal normalization. -/
structure ViaPier (Y : P.Pier S l) {Q : Space R.k} (g : P.space ⟶ Q) : Prop where
  chart : OpenImm (pierChart Y)
  charts {U : Space R.k} (u : U ⟶ Y.space) :
    PQPChart u → PQPChart (u ≫ pierChart Y)
  dim_eq : (↑(Fintype.card (S.Full l) + P.dim) : ℤ) =
    S.overhead l + ((S.dim + P.dim : ℕ) : ℤ)
  origin : Origin R.p (shoreMap S l g) (Fintype.card (S.Full l) + P.dim)
  formula (z) (hz : BM.push (shoreMap S l g) z = fundamental _) :
    ∀ {U : Space R.k} (u : U ⟶ Y.space),
      PQPChart u → ECy.eval u Y.water = etPull (u ≫ pierChart Y) z

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Source
