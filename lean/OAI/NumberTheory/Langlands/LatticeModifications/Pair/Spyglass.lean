module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.AF.Untri
public import OAI.NumberTheory.Langlands.ATBasic

/-!
# Extending a station

Same format and explicit wires, along a price-preserving map.
The station there also backs readings by programs. Any issued
program for an upstairs charge still works for the corresponding
downstairs charge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
variable {b : Base S} {s : Format}

structure Spyglass (x : Station b s) {D : TriCat.{0}} (go : AF b.cat.ac D.ac) where
  price : Price D
  coeff : Ac.{0}
  [abel : Abel coeff]
  [measured : Measured coeff]
  screen : Screen s D coeff
  loc : AF x.coeff coeff
  read (i) : AI ((x.screen.view i).seq loc) (go.seq (screen.view i))

attribute [instance] Spyglass.abel Spyglass.measured

namespace Spyglass

variable {D : TriCat.{0}}

abbrev base (b : Base S) (go : AF b.cat.ac D.ac) : Base S where
  cat := D
  w := b.w.seq go
  insert B a h := go.iso (b.insert B a h)

variable {go : AF b.cat.ac D.ac} {x : Station b s} (t : Spyglass x go)

abbrev station : Station (base b go) s where
  price := t.price
  coeff := t.coeff
  screen := t.screen
  real := x.real.seq t.loc
  wire := x.wire
  edge := x.edge
  compare i := ((x.compare i).post t.loc).trans ((t.read i).pre b.w)

structure Good : Prop where
  display : x.price.Display t.price go.untri
  scale : t.loc.Scales 1
  projects : t.screen.Projects t.price
  matchEdge a k n :
    ((t.read _).app (b.w a)).hom ≫ₐ (t.screen.edge k n).app (go (b.w a)) =
    t.loc.map ((x.screen.edge k n).app (b.w a)) ≫ₐ ((t.read _).app (b.w a)).hom

/-- Along this extension, every run upstairs can be replayed downstairs. -/
structure Valid : Prop where
  stationGood : t.station.Good
  run {χ} (r : Run t.station) :
    r.Sound χ → ∃ q : Run x, q.p = r.p ∧
      q.Sound (χ ∘ go.untri.obj) ∧ ∀ ⦃v : S⦄ (U : Sb (x.box ⊗ₒ v)), q.score U = r.score U

variable {t}
variable {bank : Bank S}

theorem Valid.powered (h : t.Valid) {χ} (p : Powered bank t.station χ) :
    Powered bank x (χ ∘ go.untri.obj) := by
  intro s c
  obtain ⟨r, s, e⟩ := p _ c
  obtain ⟨q, _, t, k⟩ := h.run r s
  exact ⟨q, t, fun a i => (k _).trans_le (e a i)⟩

theorem Valid.quotes (h : t.Valid) {χ B} (p : Quotes bank t.station χ B) :
    Quotes bank x (χ ∘ go.untri.obj) B := by
  obtain ⟨l, _, _, p, q, r⟩ := p
  exact ⟨l, _, _, h.powered p, h.powered q, fun _ => r _⟩

end Spyglass
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
