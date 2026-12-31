module

public import OAI.NumberTheory.Langlands.Panel
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Panels by generators and relations

A second presentation of panel operators, designed to ease extending
them to bigger categories and limits.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Panel

open scoped Ac
open MeasureTheory

inductive Gen (Ω : Type)
  | proj {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ)
  | gate (e : Equiv.Perm Ω)

inductive Word (Ω : Type)
  | atom (g : Gen Ω)
  | id
  | seq (x y : Word Ω)
  | compl (x : Word Ω)

variable {Ω : Type}

def Word.proj {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) :
    Word Ω := .atom (.proj p x t)

def Word.gate (e : Equiv.Perm Ω) : Word Ω := .atom (.gate e)

/-- Relations on generators. -/
inductive Rule : Word Ω → Word Ω → Prop
  | idem {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) :
      Rule (.seq (.proj p x t) (.proj p x t)) (.proj p x t)
  | lower {ι κ : Type} [Fintype ι] [Fintype κ]
      (p : Page Ω ι) (q : Page Ω κ) {x y} (h : p.point x = q.point y)
      {s t : ℝ} (hst : s ≤ t) :
      Rule (.seq (.proj p x t) (.proj q y s)) (.proj p x t)
  | comm {ι : Type} [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) (s t : ℝ) :
      Rule (.seq (.proj p x s) (.proj p y t)) (.seq (.proj p y t) (.proj p x s))
  | gate_one : Rule (.gate 1) .id
  | gate_mul (e e' : Equiv.Perm Ω) :
      Rule (.gate (e * e')) (.seq (.gate e) (.gate e'))
  | gate_proj {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) (e : Equiv.Perm Ω) :
      Rule (.seq (.proj p x t) (.gate e)) (.seq (.gate e) (.proj (p.comap e) x t))

/-- Specified joint laws for pairs of cuts on a page. -/
structure Law (Ω : Type) where
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  pair : {ι : Type} → [Fintype ι] → Page Ω ι → (ι → ℝ) → (ι → ℝ) → Measure (ℝ × ℝ)
  prob {ι : Type} [Fintype ι] (p : Page Ω ι) (x y) : IsProbabilityMeasure (pair p x y)
  mom {ι : Type} [Fintype ι] (p : Page Ω ι) (x y) :
    (∫ z, z.1 * z.2 ∂pair p x y) = rate * p.dot x y

/-- Idempotents with prescribed numerical laws. -/
inductive Law.Prices (L : Law Ω) : Word Ω → ℝ → Prop
  | single {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) (t : ℝ) :
      Prices L (.proj p x t) ((p.gauss L.rate x).real (Set.Ici t))
  | pair {ι : Type} [Fintype ι] (p : Page Ω ι) (x y : ι → ℝ) (s t : ℝ) :
      Prices L (.seq (.proj p x s) (.proj p y t)) ((L.pair p x y).real (Set.Ici s ×ˢ Set.Ici t))
  | compl {w : Word Ω} {r : ℝ} (h : Prices L w r) : Prices L (.compl w) (1 - r)

variable {C D : Ac} {F : AF C D}

abbrev Action (Ω : Type) (F : AF C D) := Gen Ω → AT F F

namespace Action

@[simp]
def eval (p : Action Ω F) : Word Ω → AT F F
  | .atom g => p g
  | .id => .id _
  | .seq x y => (p.eval x).seq (p.eval y)
  | .compl x => AT.id _ - p.eval x

def Algebraic (p : Action Ω F) : Prop :=
  ∀ ⦃x y⦄, Rule x y → ∀ X, (p.eval x).app X = (p.eval y).app X

def Prices [Abel C] [Measured C] [Abel D] [Measured D]
    (p : Action Ω F) (L : Law Ω) : Prop :=
  ∀ ⦃x r⦄, L.Prices x r → ∀ X, (len D).rk ((p.eval x).app X) = len C X * r

end Action

def _root_.OAI.NumberTheory.Langlands.PanelOps.action (P : PanelOps Ω C D) : Action Ω P.J
  | @Gen.proj _ _ _ p x t => P.proj p x t
  | .gate e => (P.gate e).hom

end OAI.NumberTheory.Langlands.Panel
