module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.TokenPocket
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.Reach
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Harbor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Frame
public import OAI.NumberTheory.Langlands.Layout.Stitch

/-!
# Receipt at a clock tick

All the data for a Bay and its Routing, as well as views into panels
at every width. Low Layouts exist at the broadest window and line up
with all relevant highs. This is the arithmetic input for the budget.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Real Sight ArithmeticGeometry.Langlands.Adic

abbrev Challenge.rate (c : Challenge) (t : ℕ) : ℝ := (log (Nat.card (c.First t)))⁻¹

structure Receipt (c : Challenge) (t : ℕ)
    {X : GradeSys.{0}} (M : Signals (c.Page t) X) where
  W₁ : PosReal
  S : GradeSys.{0}
  B : Shares.{0}
  γ : AbsGal c.P.F → B → AbsGal c.P.F
  G : Type
  [mul : Mul G]
  H : ℝ
  ρ : Gp c.P.p → G
  lens : Lens X S G H
  base (g : AbsGal c.P.F) : Line G H B
  W₀ : PosReal
  P (w : PosReal) : Panel.Normal (c.Page t) (c.rate t)
  view (w : PosReal) : View (P w).panel M lens w (P w).X
  high (w : PosReal) (θ : Harbor c.P) : Layout (P w).X B
  Key (k : c.C.Ax) : Type
  [finite : ∀ k, Finite (Key k)]
  low (k : c.C.Ax) : Layout (P W₀).X (Key k)
  coin (k : c.C.Ax) : Key k → c.Coin k

namespace Receipt

open ArithmeticGeometry.Langlands

attribute [instance] mul finite

variable {c : Challenge} {t : ℕ} {X : GradeSys.{0}} {M : Signals (c.Page t) X}
  (r : Receipt c t M)

def line (θ : Harbor c.P) : Line r.G r.H r.B :=
  (r.base θ.g).shift (θ.j * Real.log c.P.Q) (r.ρ (c.P.base.galMap θ.h))

def label (θ : Harbor c.P) (m : r.B) : AbsGal c.P.F :=
  c.P.loc.galMap θ.h * r.γ θ.g m

structure OK : Prop where
  total : r.B.total = 1
  near (g m s k) :
    Word.mk 1 ((c.P.sheet s).a (r.γ g m) k) = Word.mk 1 ((c.P.sheet s).a g k)
  clear {d : Drift c.P.p} (q : d.Trial) : (t : ℝ) ^ 200 ≤ q.contact → Clear q r.G
  strength (g m) :
    (100 * 2 ^ t : ℝ) * r.W₁.val ≤
      ((r.base g).mark m).order * exp (((r.base g).mark m).left)
  le : r.W₁.val ≤ r.W₀.val
  divide : ∃ n : ℕ, r.W₀.val = r.W₁.val * n
  sparse (w) : (r.P w).panel.Sparse
  lane (w θ) : (r.view w).Lane (r.line θ) (r.high w θ)
  defect (w : PosReal) (θ : Harbor c.P)
      (hw : r.W₁.val ≤ w.val * (2 ^ (t ^ 30) * (c.P.Q : ℝ) ^ θ.j)) :
    (r.high w θ).defect (len _) ≤ 1 / t
  defect_low (k) : (r.low k).defect (len _) ≤ 1 / t
  stitch (k) (θ : Harbor c.P) (hθ : θ.j ≤ c.J t) :
    (r.low k).Stitch (len _) (r.high r.W₀ θ)
      (fun a m => c.Reach t θ.j (r.coin k a).u (r.label θ m)) (1 / t)

end Receipt

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
