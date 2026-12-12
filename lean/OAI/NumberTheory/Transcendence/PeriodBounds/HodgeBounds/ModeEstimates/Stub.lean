module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Width
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticGates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.PrescribedBranch


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation VolumeComparison Puiseux CompositeHeights
open scoped Alphabet

variable [Digit] {V : Chapel} {I : Type} {a : Hour V I}
  {t : Tent V} {J : Type} {b : J → TestBlocks V} {l : ∀ j, WindingLayout (b j) a}
  {K : Type} [Field K] {ι : Type} {k η : ℝ} {n : ℕ}

namespace WindingLayout

variable {z : TestBlocks V} {e : ℕ+}

open ModeEstimates Matrix

/-- The label register at tones width. -/
abbrev tab (L : WindingLayout z a) (k η : ℝ) (n : ℕ) (B : ι → ℕ) : Reg ι :=
  ((pageReg B n L.X).prod (pageReg B n L.Y)).prod (modes k η n B)

variable {L : WindingLayout z a} (m : L.LoopData t e)

def LoopData.fleet (φ : K →+* qbar) (k η : ℝ) (n : ℕ) (B : ι → ℕ) : Fleet Bool K (L.tab k η n B) :=
  fun i => m.split φ (pageLen B n) i (count k η n B i)

def LoopData.face {j : I} (p : a.Choice j) (k η : ℝ) (n : ℕ) (B : ι → ℕ) (i : ι) (s w : ℂ) :
    GL (L.tab k η n B i) ℂ :=
  m.listen p s w (pageLen B n) i (count k η n B i)

end WindingLayout

namespace ArithmeticGates

/-- Primitive gate criterion through a measurement job.
The job parameter is b∈ℕ, cloud scale B=b+1. -/
inductive Basic (q : ArithmeticGates t l) (φ : K →+* qbar) (k η : ℝ) (n : ℕ) :
    ∀ X : Reg ℕ, Fleet Bool K X → Prop
  | title (j : J) : Basic q φ k η n _ ((q.loopData j).fleet φ k η n Nat.succ)

variable [NumberField K]

/-- Field-wide and job-independent. `W` pole offset, `H` arch offset.
The unit in `W` is **base** poles. -/
structure Receipt (q : ArithmeticGates t l) (φ : K →+* qbar) (N : ℕ) (X : ℝ) where
  wage : Wage K
  W : ℕ
  H : ℝ
  ζ : K
  prim : IsPrimitiveRoot ζ q.e
  tariff : Tariff a t φ (fun d => wage.paid q.e (N*d + W)) N X ∅
  split (j : J) : (q.loopData j).Split φ (fun d => wage.paid q.e (N*d + W))
  listen (j : J) {i : I} (p : a.Choice i) (hp : a.TunedIn p t.g) :
    (q.loopData j).Listen p N H
  N_pos : 0 < N
  X_one : 1 ≤ X

variable {q : ArithmeticGates t l} {φ : K →+* qbar} {N : ℕ} {X : ℝ}

def Receipt.branchAt (r : q.Receipt φ N X) (S : Bool → ℝ) : FourierGates.PrescribedBranch K :=
  ⟨q.e, r.ζ, r.prim, S⟩

abbrev Receipt.price (r : q.Receipt φ N X) (d : ℕ) : GrowthBudget K (mesh q.e) :=
  r.wage.paid q.e (N*d + r.W)

end ArithmeticGates

variable [NumberField K]

/-- Copy of paid for transport along mesh equalities (use when E = mesh e). -/
def CompositeHeights.Wage.paidOn (w : Wage K) (e : ℕ+) (E : Bool → ℕ+) (m : ℕ) : GrowthBudget K E :=
  { w.paid e m with m := pin e m }

omit [Digit] [NumberField K] in
theorem FourierGates.PrescribedBranch.e_eq_mesh (g : FourierGates.PrescribedBranch K) : g.e = mesh g.d := by
  funext j
  cases j <;> rfl

namespace ArithmeticGates.Receipt

variable {q : ArithmeticGates t l} {φ : K →+* qbar} {N : ℕ} {X : ℝ} (r : q.Receipt φ N X)

abbrev priceOn (E : Bool → ℕ+) (d : ℕ) : GrowthBudget K E :=
  r.wage.paidOn q.e E (N*d + r.W)

def sale (k η : ℝ) (n : ℕ) (E : Bool → ℕ+) (i : ℕ) : GrowthBudget K E :=
  r.priceOn E (ModeEstimates.count k η n Nat.succ i)

end ArithmeticGates.Receipt
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
