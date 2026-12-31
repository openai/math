module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Chamber
public import OAI.NumberTheory.Langlands.AR.Passive
public import OAI.NumberTheory.Langlands.Win.Copy.RawCopy
public import OAI.NumberTheory.Langlands.PagesProd
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Slate
public import OAI.NumberTheory.Langlands.Win.RawFlow

/-!
# Passive window copy at a row

A payload at one row in an arithmetic system and one place.
The system has a passive transition P with alphabet Ω×Ξ.
The payload is a graded copy of an input system T, in windows
of the row extended by P. This copy must be independent from
all specializations of generic cuts of the original row.
It is compatible with designated signals, for the smaller alphabet Ω.

Such payloads sit between passive Bellman geometry and a chamber
for a panel on the assembled diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open scoped Ac

variable {Ω Ξ I : Type} {n : I → ℝ} {R S : AR n}

variable (P : AR.Passive (Ω × Ξ) R S) (d : S.Stationary) (v : I) (x : R.C)

/-- Extended window on a row. -/
abbrev XP := S.win v (P.row x)

def spoke (g : Panel.Gen (Ω × Ξ)) (a b : ℝ) :
    Mor (XP P v x a b) (XP P v x a b) :=
  ((S.win v).map ((P.rowOp g).app x)).seg a b

variable (Ξ)

def lamp {ι : Type} [Fintype ι] (p : Page Ω ι) (z : ι → ℝ) (t : ℝ) :
    Panel.Gen (Ω × Ξ) :=
  .proj (p.prod (.one Ξ)) (Sum.elim z 0) t

def knob (e : Equiv.Perm Ω) : Panel.Gen (Ω × Ξ) :=
  .gate (e.prodCongr (.refl _))

variable {Ξ} {T : GradeSys.{0}}

/-- Payload at one row. -/
structure Cell (M : Signals Ω T) where
  page : Win.Copy T (d.clock v (P.row x))
  mixed (u : Sb (R.gen x)) (w : PosReal) :
    page.Free (w := w) (P.winSub v (R.sp v u 0 w))
  slice {ι : Type} [Fintype ι] (p : Page Ω ι) (z : ι → ℝ) (t : ℝ)
      {w U} (h : M.mark (p.point z) t w U) :
    page.map w U = (spoke P v x (lamp Ξ p z t) 0 w).range
  gate (w U e) :
    page.map w (M.pull e w U) = (spoke P v x (knob Ξ e) 0 w).push (page.map w U)

/-- Extend a window cut to the passive row. -/
def leftRaw {w : PosReal} (U : Win.Raw (R.win v x) w) : Win.Raw (XP P v x) w :=
  P.winSub v U

open ArithmeticGeometry.Langlands.Adic
variable {P d v x} {M : Signals Ω T} (C : Cell P d v x M)
variable {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {G : Type}
variable (B : Bank T Key) (r : Slate G Key) (s : Shot r.q)

/-- Sample transfer on the extended row. -/
abbrev CellFlow (P : AR.Passive (Ω × Ξ) R S) (v : I) (x : R.C)
    (r : Slate G Key) (s : Shot r.q) :=
  Win.RawFlow (XP P v x) r.w r.v s.B

/-- Requested key cuts are matched by the transfer. -/
def Cell.Mail (F : CellFlow P v x r s) : Prop :=
  ∀ k ∈ r.keys, ∀ t ∈ Set.Icc 0 r.N, ∀ a,
    F.map (fun i => C.page.map r.w (B.cut k (s.x i).val r.w t a)) =
    C.page.map r.v (B.cut k r.q.c r.v t a)

variable {r s}

/-- Error of transfer (one-sided) for cuts on the original row. -/
def toll (F : CellFlow P v x r s)
    (U : s.B → Win.Raw (R.win v x) r.w) (V : Win.Raw (R.win v x) r.v) : ℝ :=
  gap (leftRaw P v x V) (F.map (fun i => leftRaw P v x (U i)))

variable (r)

/-- Marker tolls within budget, with factor d adjusting length units. -/
def Stamped [Mul G] (ρ : Gp p → G) (d : ℝ)
    (U : Marker G → Win.Raw (R.win v x) r.w)
    (V : Marker G → Win.Raw (R.win v x) r.v)
    {s : Shot r.q} (F : CellFlow P v x r s) : Prop :=
  ∀ m ∈ r.ms,
    toll F (fun i => U (r.src ρ s m i)) (V (r.tgt ρ m)) ≤
      r.v * (d * m.mass) * (10 / r.N)

variable {r}

/-- Final payload property at this row. Source uses caps supplied by generic
cuts as in kit marker bounds; target actual spots. Standard length scale. -/
def Cell.Funded [Mul G] (ρ : Gp p → G)
    (mask : Marker G → Sb (R.gen x))
    (spot : Marker G → (w : PosReal) → Win.Raw (R.win v x) w) : Prop :=
  ∀ r : Slate G Key, ∃ (s : Shot r.q) (F : CellFlow P v x r s),
    C.Mail B r s F ∧ Stamped r ρ 1
      (fun m => R.sp v (mask m) 0 r.w) (fun m => spot m r.v) F

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
