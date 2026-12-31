module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelCurrent
public import OAI.NumberTheory.Langlands.AG.Rows
public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree

/-!
# Receipts at ordinary wells
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel
open AG Space _root_.CategoryTheory Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}
  {x : S.atlas O.level (baseAlg R.k)}

def Dry (M : Farm O) (f : M.space ⟶ O.space) (s : Cup.Stroke M.gd)
    (y : O.space (baseAlg R.k)) : Prop :=
  bpt (here y) ∉ ptMap f '' s.zeros

/-- Through-site horizontal relation with the negative stroke class. -/
def Stretch (M : Farm O) (f : M.space ⟶ O.space) (s : Cup.Stroke M.gd)
    (y : O.space (baseAlg R.k)) (u : M.special.gd.lineR) (t : ℝ) : Prop :=
  ∀ {V : Space R.k} (v : V ⟶ M.special.space), PerfectQP V →
    v ≫ M.spIncl ≫ f = toPt _ ≫ here y →
    send v (RealCoeff.map (EPic.forget _) (u + t • GD.linePull M.gdSp s.cl)) = 0

variable [NeZero O.level]

def hose (c : Comb x) {A : R.Alg} (v : c.X A) :
    Option S.Rung → A
  | none => core.proj _ _ (c.time.app v)
  | some i => core.proj _ _ (c.z.app v i)

/-- `price` is the minimum weighted valuation (discard terms at zero). -/
def sprays {k : Type} [CommRing k] {ι : Type} (A : ValEnv k) (N : ι → ℕ) (a : ι → A.R) (price : ℝ) : Prop :=
  (∀ i, a i ≠ 0 → price ≤ N i * A.val (A.ι (a i))) ∧
    ∃ i, a i ≠ 0 ∧ price = N i * A.val (A.ι (a i))

structure Wet (M : Farm O) (f : M.space ⟶ O.space) (s : Cup.Stroke M.gd)
    (y : O.space (baseAlg R.k)) (c : Comb x) (N : Option S.Rung → ℕ) : Prop where
  pos (i) : 0 < N i
  formula (A : ValEnv R.k) (z : M.space A.R)
    (hc : A.center (f.app z) = bpt (here y))
    (v : c.X A.R) (e : c.inc.app v = O.forget.app (f.app z))
    (hw : c.W.app v = fun _ => 0)
    (ht : core.proj _ _ (M.t.app z) ≠ 0)
    (l : s.L.val.Frame z) :
    sprays A N (hose c v) (A.val (A.ι (l.coeff (s.s.eval z))))


variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
  [Good (pt R.k)] [ChernAPI R.k]

class NozzleAPI (S : Shape R) : Prop where
  local_bill {O : Layer S} [NeZero O.level]
      {M : Farm O} {f : M.space ⟶ O.space} {m n}
      (hf : LiesOver M f m)
      {x : S.atlas O.level (baseAlg R.k)} {c : Comb x}
      (hc : OpenImm c.inc) (ho : c.Oriented)
      {y} {s : Cup.Stroke M.gd} (hs : Vertical (M := M) s)
      {ls} {q} {θ : ECy M.space n}
      (hr : Receipt M f θ s ls y c q) :
      (Dry M f s y → q = 0) ∧
      (n = S.overhead O.level + S.dim + 1 → ls.length = S.dim →
       IsoAbove f O.generic → O.Flows f θ →
       ∀ {N}, Wet M f s y c N →
       ∀ {ts}, List.Forall₂ (Stretch M f s y) ls ts →
       q = ts.prod * ∏ i, (N i : ℝ))

end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
