module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste.Pay
public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Seller
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Garland.Cafe

/-! # Assembled unary run data -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce

open FieldSetup Wall Insertion
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p} {h : Hall u l}
  {x : h.Blaze}

structure Sale (x : h.Blaze) where
  b : ℕ
  D : ℕ
  y : x.G.Socket → ℝ
  chart : x.G.Chart b
  L : ℝ
  K₀ : ℝ
  I : Type
  [finite : Fintype I]
  [order : LinearOrder I]
  [many : Nonempty I]
  π : I → x.G.marks.Song b
  Z : Type 1
  w : Bean Z Unit I
  θ : ℝ
  η : ℝ
  E : ℝ
  P : ℝ
  g : ℝ
  m : Panes h
  a : Baste I
  H : ℝ
  ε : ℝ

attribute [instance] Sale.finite Sale.order Sale.many

namespace Sale
variable (r : Sale x)

abbrev χ := x.G.hope p r.y
abbrev score := r.chart.score ∘ r.π
abbrev tax := r.a.tax r.E
abbrev plus := r.a.plus r.score r.E

def wing (d : x.Dock) : x.G.Socket → ℝ :=
  fun k => if k.1 = d then 1 else 0


def send (d : x.Dock) (i : r.I) : x.G.Order r.b :=
  ⟨⟨r.a.c.σ, r.π i, r.tax i⟩, r.y, wing d⟩

abbrev orders (k : r.a.knot) (d : x.Dock) :=
  fun j : k.paid => r.send d (k.vote j)

abbrev yummy (c) := fun t : (Σ i, h.pose i) =>
  Flavor r.m r.θ c r.w r.D r.π r.χ r.η t.2

structure Pre : Prop where
  wage (k) : r.y k ∈ Set.Ioo 0 (x.G.full x.width k)
  wages (k) : r.y k ∈ Set.Icc r.L⁻¹ r.L
  rate : 0 < r.θ
  strong : Baste.Strong r.w r.score r.χ r.K₀ r.η r.E r.P r.g
  sound : r.a.Sound r.w r.g
  clear : r.m.Clear
  ceiling : 0 < r.H
  gap : 0 < r.ε

structure Ready (c : ℝ) : Prop extends r.Pre where
  trial : r.a.Trial r.w r.P c

variable {r} {c : ℝ}

lemma Ready.tax_pos (hr : r.Ready c) (i) : 0 < r.tax i :=
  mul_pos hr.strong.amp (hr.trial.hier.pos ..)

lemma Ready.tax_le (hr : r.Ready c) (i) : r.tax i ≤ r.E :=
  mul_le_of_le_one_right hr.strong.amp.le (hr.sound.upper i)

lemma Ready.cash (hr : r.Ready c) : 0 < r.θ * c :=
  mul_pos hr.rate hr.trial.money

end Sale
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
