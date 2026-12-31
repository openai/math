module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI

/-!
# Realizing physical dictionaries

P8 exact response, physical scene interface. The geometric inputs to the abstract
calibration problem, for actual profiles on raw word wires.
-/

@[expose] public section

noncomputable section

open Filter ProbabilityTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Probability.Langlands.Cov Noise Fwd Response

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ : Type} [Fintype υ]
  {I : Type}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Cast a complex vector to a row or a column. -/
def orient : Ori → ℂ → ℂ
  | .low => conj
  | .high => id

namespace Calendar

variable (c : Calendar s υ I)

/-- A raw row expansion by modest coefficients. -/
def Expansion {n : ℕ} (r : c.Row) (basis : Fin n → c.Row) (γ : c.Pane → Fin n → ℂ) : Prop :=
  ∀ᶠ a in c.all, ∃ f : Fin n → E, (∀ j, (c.d a.1).Modest (f j) ∧ s.σ (f j) = γ a j) ∧
    r a = ∑ j, (c.d a.1).red (f j) • basis j a

/-- A raw dictionary: dual rows and columns with exact Gram contractions
up to scalar factors. -/
structure Dictionary (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (n : ℕ) where
  basis : Module.Basis (Fin n) ℂ V
  row : Ori → Fin n → c.Row
  factor : Ori → Fin n → c.Pane → ℂ

/-- Gaussian raw representatives on a common page. -/
def IID {l : ι → ℕ} (ξ η : Tits (c.Space l)) : Prop :=
  ∃ f g, c.Rep f ξ ∧ c.Rep g η ∧
    ∀ᶠ i in c.u, (f i).pairLaw (g i) = (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Representation by Gaussian raw endpoints. -/
def Normal {l : ι → ℕ} (n : ℕ) (ξ : Tits (c.Space l)) : Prop :=
  ∃ f, c.Rep f ξ ∧ ∀ᶠ i in c.u, (f i).law = gaussianReal 0 n

namespace Dictionary

variable {c} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {n : ℕ} (d : c.Dictionary V n)

structure Valid : Prop where
  tends (b j) : Tendsto (d.factor b j) c.all (𝓝 1)
  gram (j k) : ∀ᶠ a in c.all, ∃ x,
    (c.d a.1).Modest x ∧
    s.σ x = d.factor .low j a * d.factor .high k a * ⟪d.basis j, d.basis k⟫_ℂ ∧
    (d.row .low j a) ⬝ᵥ (d.row .high k a) = (c.d a.1).red x

/-- Exact line hit up to a scalar perturbation of the marker. -/
def Hit (b : Ori) (r : c.Row) (v : V) : Prop :=
  ∃ z, Tendsto z c.all (𝓝 1) ∧
    c.Expansion r (d.row b)
      (fun a j ↦ z a * orient b ((d.basis.repr v) j) / d.factor b j a)

/-- Approximate hit by expansion on a fixed basis, used on full sheets. -/
def Near (b : Ori) (r : c.Row) (v : V) : Prop :=
  ∃ γ, c.Expansion r (d.row b) γ ∧
    ∀ j, Tendsto (fun a ↦ γ a j) c.all (𝓝 (orient b ((d.basis.repr v) j)))

/-- Response graphs and explicit comparisons. -/
structure Realization (l : ι → ℕ) where
  bath (b : Ori) : Bath ι (0 : c.Space l)
  seat (b P) : UltraLimit.Represents (fun i ↦ (c.d i).seat l (temper b P)) ((bath b).pt P)
  graph (b : Ori) : Graph (bath b) V
  dual : (graph .low).Dual (graph .high)
  line {b r v} (h : d.Hit b r v) (w : Sensor ι) :
    c.Rep (c.reading b r w) ((graph b).line v (w.vec b))
  trace {b r v} (h : d.Hit b r v) (i : ι) :
    (graph b).TraceGoal v (axis i) ↔ c.Cap (l i) b r
  normal (b) {m : ℕ} (v : Fin m → V) {x : Fin m → Vec ι} (hx : LinearIndependent ℂ x) :
    c.Normal m ((graph b).ep v x)
  iid (b) (v w : V) {x y : Vec ι} (hxy : LinearIndependent ℂ ![x,y]) :
    c.IID ((graph b).line v x) ((graph b).line w y)
  sheet (hn : n < Fintype.card ι) {b} {r : Fin n → c.Row} {v : Fin n → V}
    (hv : LinearIndependent ℂ v) (h : ∀ j, d.Near b (r j) (v j))
    (e : Fin n ↪ ι) :
    c.Rep (fun i ↦ (c.d i).T.draw
      (fun j ↦ (c.d i).sheet b (fun k ↦ r k ⟨i,j⟩) e))
      ((graph b).ep v (axis ∘ e))

end Dictionary
end Calendar

/-- Compare one-step rays in a fixed date. -/
def Date.test (d : Date s υ) (l : ι → ℕ) (b : Ori)
    (w : Sensor ι) (r : d.pane → d.Row) : d.Flag ι :=
  d.seat l 1 + d.T.draw (fun j ↦ d.read b (r j) w)

/-- Physical package over fixed hardware constants. -/
structure Package (s : Setup E K) (υ : Type) [Fintype υ] : Prop where
  realization {I : Type} {c : Calendar s υ I} (hc : c.Valid)
      {ι : Type} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι)
      {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      {n : ℕ} {d : c.Dictionary V n} (hd : d.Valid) (l : ι → ℕ) :
    Nonempty (d.Realization l)
  transfer {I : Type} {c : Calendar s υ I} (hc : c.Valid)
      {n : ℕ} {r : c.Row} {sibling : Fin n → c.Row} {γ : c.Pane → Fin n → ℂ}
      (tap : Fin n) (he : c.Expansion r sibling γ)
      (ht : ∀ j, Tendsto (fun a ↦ γ a j) c.all (𝓝 (if j = tap then 1 else 0)))
      {b : Ori} {level : ℕ} (h : ∀ j, c.Cap level b (sibling j)) :
    c.Cap level b r
  patch {ι : Type} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι)
      (l : ι → ℕ) (b : Ori) (w : Sensor ι) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ N, ∀ (d : Date s υ), N ≤ d.k → d.Valid →
      ∀ r r' : d.pane → d.Row,
        (∀ j, ∃ x, d.Modest x ∧ ‖s.σ x - 1‖ ≤ δ ∧ r' j = d.red x • r j) →
        dist (d.test l b w r) (d.test l b w r') ≤ ε

class Realizable : Prop where
  package {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (s : Setup E K) (υ : Type) [Fintype υ] : Package s υ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
