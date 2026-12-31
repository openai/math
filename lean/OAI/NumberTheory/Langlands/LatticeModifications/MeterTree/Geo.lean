module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Coil
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint

/-!
# Column-bill theorem, geometric API

The fee at one sector follows from a scene and local gap bounds,
under envelope hypotheses only depending on the packet presentation
and possible shears. No envelope assumptions in the scene.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

open Matrix Rates Period Digit Real

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Padic lattice permits a scalar shear into the other lattice. -/
def Permits (g g' : GL ι ℚ_[p.val]) (c : ℚ) : Prop :=
  ∀ x ∈ Period.lat g, c • x ∈ Period.lat g'

/-- Column lift conditions from Sheet.Valid plus actual framed lift. -/
structure Caned (Z : ℝ) (X : Sheet p ι) : Prop where
  col_le (u : ℝ) (hu : u ∈ slit p) : X.col u ≤ X.U
  lift (u : ℝ) (hu : u ∈ slit p) :
    X.col u ⊔ Fr.deep p ι (Z * exp (-u)) = Fr.span (Z * exp (-u)) (X.T.M u)
  frame (u : ℝ) (hu : u ∈ slit p) : ∃ Y : Fr p ι, X.col u = columnsOf Y

/-- Packet envelope. All lifts to depth Z are made with respect to
upper frames. Provide also a tighter common upper to this depth, with
room to expand by K powers of p. Normal shears lightweight. -/
structure Clear (Z : ℝ) (v : T.Row → Sheet p ι) (a : T.Pool → ℚ) : Prop where
  pos : 0 < Z
  caned (i) : Caned Z (v i)
  edge (e : T.Edge) : Permits (v e.src).g (v e.dst).g ((T.loom p a).ins e)
  pair (hp z) : Permits (v (z, T.left)).g (v (z, T.right hp)).g (a z)
  room : ∃ (K : ℤ) (h : GL ι ℚ_[p.val]),
    (∀ i, Fr.SubTo Z (v i).T.M (fun _ => Fr.rat h)) ∧
    (∀ i, Permits h (v i).g ((p.val:ℚ)^(-K))) ∧
    2 + (T.b:ℤ)*T.N ≤ K ∧
    (T.pair = true → ∀ z, ∃ k : ℤ, a z = (p.val:ℚ)^k ∧ 1 + k ≤ K)

/-- Width budget, in temperature units. -/
structure Allowed (Z : ℝ) (g : T.Dial) (R : Reserve) (L : ℕ) : Prop
    extends Fits g R L where
  room : g.2 none + R.cap 0 ≤ Z
  peak (k : ℕ) (hk : k ≤ L) : R.cap k ≤ R.cap 0

/-- At a sector (u, m), scene precisions are requested by the gaps and
the reserve; tariff losses have to fit at physical scale. -/
structure Fires (D L : ℕ) (v : T.Row → Sheet p ι) (a : T.Pool → ℚ)
    (g : T.Dial) (R : Reserve) (u : ℝ) (m : ℤ) (F : T.Tariff) : Prop where
  scene : Scene D L m a F (fun i => (v i).T.M u)
    (fun z => (g.2 z + need R z) * exp (-u))
    (fun z => need R z * exp (-u))
  edge (e : T.Edge) (he : e.path.length < L) :
    exp u * phase p D m e.path.length * F.loss e.lane e.path e.slot ≤ R.defect e.path.length
  pair : T.pair = true → ∀ z, T.level z ≤ L →
    need R z + exp u * phase p D m (T.level z) * F.normalLoss ≤ g.2 z

/-- Geometry API: sector fee, blank fee and column lifts to arrange
presentations. Proof block for P4 circuit frontend. -/
class GeoAPI : Prop where
  fee {T : MeterTree} {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {D L : ℕ} {v : T.Row → Sheet p ι} {a : T.Pool → ℚ}
    {Z : ℝ} {g : T.Dial} {R : Reserve} {u : ℝ} {m : ℤ} {F : T.Tariff}
    (hc : Clear Z v a) (hg : Allowed Z g R L)
    (hu : u ∈ slit p) (hf : Fires D L v a g R u m F) :
    Sheet.part v ((T.loom p a).top L).mat (mask L (temp g)) u =
      score g L F + exp u * (p.val:ℝ)^m * cost (p.val^D : ℝ) L F
  blank {p : Nat.Primes} {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (v : ρ → Sheet p ι) (B : Matrix ρ ρ ℚ) : Sheet.bill v B 0 = 0
  columns {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ℝ} (t : Traj p ι) (g b : GL ι ℚ_[p.val])
    (hz : 0 < Z) (h : Fr.SubTo Z t.M (fun _ => Fr.rat g)) :
    ∃ col, Caned Z (⟨t, g, b, col⟩ : Sheet p ι)

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
