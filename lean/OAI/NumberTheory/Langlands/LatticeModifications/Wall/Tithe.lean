module

public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Crop.Detailed
public import OAI.NumberTheory.Langlands.AG.Cup.API
public import OAI.NumberTheory.Langlands.AG.ECy.Clip
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import OAI.NumberTheory.Langlands.AG.Dense

/-!
# Minting charges by vertical intersection

Geometry across top points of the special fibre on one Farm, with the input
total cycle (current) and degree still arbitrary.

Interface:
* `Farm.Fertile`: geometry input.
* `Crop.Minted`: crop realizes a normalized current.
* `M.mint`: canonical choice of such a crop. Under Fertile and positivity,
  `h.minted` proves the output is Minted, via API.

Every mass is normalized by the **effective** (not framed) dimension factorial.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {R : Roster} {S : Shape R} {O : Layer S}

/-- Framed dimension. -/
abbrev Layer.fdim (O : Layer S) (d : ℕ) : ℤ := S.overhead O.level + d

namespace Farm

variable (M : Farm O)

/-- Geometry to mint charges on a Farm. -/
structure Fertile (d : ℕ) : Prop where
  chart : Charted M.space
  dim : DimLE M.space (O.fdim d + 1)
  normal : NormalP M.space
  airy : M.gd.Airy
  good : M.param.Good
  closed : ClosedImm M.spIncl
  range : Set.range (ptMap M.spIncl) = M.param.sec.zeroSet
  stage : Cup.Stage O.spAct.gd M.special.gd M.special.map
  spdim : DimLE M.special.space (O.fdim d)
  port : Cup.port M.special.gd = ⊤

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

/-- Total-space cycle at top degree. -/
abbrev Current (d : ℕ) := ECy M.space (O.fdim d + 1)

end Farm

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]

/-- Degree over a layer. -/
abbrev Layer.Tax (O : Layer S) := Cup.Degree O.spAct.gd (S.overhead O.level)

namespace Farm

/-- Specialization by refined cutting. -/
def deposit (M : Farm O) (d : ℕ) (θ : M.Current d) :
    ECy M.special.space (O.fdim d) :=
  ECy.cap (eulerAt M.param.sec M.spIncl) (O.fdim d) θ

namespace Crop

variable {M : Farm O}

/--
Crop from an effective total-space current, specialized against a degree.

`cap` is the vertical valuation formula, allowing arbitrary masks
(a subfamily `s` of the rows, matching a mask `p` on special-fibre points).
The normalization is `1 / d.factorial`: cup already measured before
any powers or exponentials.
-/
structure Minted (C : M.Crop) (d : ℕ) (θ : M.Current d) (μ : O.Tax) : Prop
    extends C.Detailed where
  fertile : M.Fertile d
  effective : ECy.Effective θ
  deposited : ECy.Effective (M.deposit d θ)
  valid : μ.Valid
  dim : C.dim = d
  top (i) : ∃ x, ptMap M.spIncl x = (C.row i).center ∧ HasDim x (O.fdim d)
  covers (x : M.special.space.Pt) : HasDim x (O.fdim d) →
    ∃! i, ptMap M.spIncl x = (C.row i).center
  cap {L : VLine M.param} {σ : L.Sec} (he : L.Extends σ) (ls)
    (hl : ls.length = d) (s : Finset C.ι) (p : Set M.special.space.Pt)
    (hp : ∀ i x, ptMap M.spIncl x = (C.row i).center → (i ∈ s ↔ x ∈ p)) :
    ∑ i ∈ s, (C.row i).eval (RealCoeff.of L.div) * C.mass ls i =
      μ.cup.app M.special.gd M.special.map ls
        (ECy.clip p (ECy.cap (eulerAt σ M.spIncl) (O.fdim d) θ)) / d.factorial
  cap_all {L : VLine M.param} {σ : L.Sec} (he : L.Extends σ) (ls)
    (hl : ls.length = d) :
    ∑ i, (C.row i).eval (RealCoeff.of L.div) * C.mass ls i =
      μ.cup.app M.special.gd M.special.map ls
        (ECy.cap (eulerAt σ M.spIncl) (O.fdim d) θ) / d.factorial

namespace Minted

variable {C : M.Crop} {d : ℕ} {θ : M.Current d} {μ : O.Tax}
    (h : C.Minted d θ μ)

include h

/-- Masked cost. -/
lemma cost (ls) (hl : ls.length = d) (s : Finset C.ι) (p : Set M.special.space.Pt)
    (hp : ∀ i x, ptMap M.spIncl x = (C.row i).center → (i ∈ s ↔ x ∈ p)) :
    ∑ i ∈ s, C.mass ls i =
      μ.cup.app M.special.gd M.special.map ls (ECy.clip p (M.deposit d θ)) / d.factorial := by
  refine Eq.trans ?_ (h.cap VLine.extends_scalar _ hl s p hp)
  change _ = ∑ i ∈ s, (C.row i).eval (VDivR.scalar _) * _
  simp

/-- Unmasked cost. -/
lemma yield (ls) (hl : ls.length = d) :
    C.yield ls =
      μ.cup.app M.special.gd M.special.map ls (M.deposit d θ) / d.factorial := by
  refine Eq.trans ?_ (h.cap_all VLine.extends_scalar _ hl)
  change _ = ∑ i, (C.row i).eval (VDivR.scalar _) * _
  simp [Crop.yield]

end Minted

end Crop

variable (M : Farm O)

/-- Data for a finite enumeration of rows. -/
structure RowTable where
  size : ℕ
  row : Fin size → M.param.Touch
  point : Fin size → M.special.space.Pt

structure RowTable.Valid {M : Farm O} (T : M.RowTable) (d : ℕ) : Prop where
  center (i) : ptMap M.spIncl (T.point i) = (T.row i).center
  top (i) : HasDim (T.point i) (O.fdim d)
  covers (x : M.special.space.Pt) : HasDim x (O.fdim d) → ∃! i, T.point i = x

/-- Arbitrary enumeration (valid when fertile). -/
def rowTable (d : ℕ) : M.RowTable :=
  letI : Nonempty M.RowTable := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  Classical.epsilon fun T => T.Valid d

def depositCell (d : ℕ) (θ : M.Current d) (i : Fin (M.rowTable d).size) :
    ECy M.special.space (O.fdim d) :=
  ECy.clip {(M.rowTable d).point i} (M.deposit d θ)

/-- The crop with this enumeration and row charge, clipped to the requested length. -/
def mint (d : ℕ) (θ : M.Current d) (μ : O.Tax) : M.Crop where
  dim := d
  ι := Fin (M.rowTable d).size
  row := (M.rowTable d).row
  mass ls i := if ls.length = d then
    μ.cup.app M.special.gd M.special.map ls (M.depositCell d θ i) / d.factorial else 0

lemma mint_mass (d : ℕ) (θ : M.Current d) (μ : O.Tax)
    (ls) (hl : ls.length = d) (i) :
    (M.mint d θ μ).mass ls i =
      μ.cup.app M.special.gd M.special.map ls (M.depositCell d θ i) / d.factorial :=
  ite_eq_left hl

end Farm

/-- Vertical crop interface. -/
class TitheAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] :
    Prop where
  rowTable_valid {S : Shape R} {O : Layer S} {M : Farm O} {d : ℕ}
    (h : M.Fertile d) : (M.rowTable d).Valid d
  minted {S : Shape R} {O : Layer S} {M : Farm O} {d : ℕ}
    {θ : M.Current d} {μ : O.Tax} (h : M.Fertile d) (he : ECy.Effective θ) (hv : μ.Valid) :
    (M.mint d θ μ).Minted d θ μ

alias Farm.Fertile.minted := TitheAPI.minted
alias Farm.Fertile.rowTable_valid := TitheAPI.rowTable_valid

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
