module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sensor

/-!
# Packet interpolation and shear: algebraic inputs for detection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac Reg

variable {R : Arith}

abbrev Lens.Row (l : Lens) := Fin l.n

def Lens.step {l : Lens} (i : l.Row) := i.val + 1

/-- Power picker `pass` on one variable; open its identity-shortening
into a finite sum of two-variable operators. -/
structure Picker (H : Axes R) (l : Lens) (δ : ℝ) where
  y : ℝ
  r : ℝ
  m : ℕ
  W : ℕ
  long : l.h ≤ y
  depth : 0 < r
  power : 0 < m
  wide : 0 < W
  room : r < δ * W
  pass : Mor (H y).E.gen (H W).E.gen
  whole : (H y).E.Integral (H W).E pass
  epic : pass.Epic
  spin (t : DyadRoot) : (H y).rot t ≫ₐ pass = pass ≫ₐ (H W).rot (t ^ m)
  short : R.G
  chop : Mor (H W).E.gen short
  ker : chop.ker = (H W).pkt idSite r
  move : l.Row → Mor ((H y).E.gen ⊗ₒ (H l.f).E.gen) (short ⊗ₒ (H l.f).E.gen)
  add : ∑ i, move i = (pass ≫ₐ chop) ⊗ₐ aid _
  packet i t :
    (move i).push (((H y).pkt (.ofDyad t) l.h).tensor ⊤) ≤
      (⊤ : Sb short).tensor ((H l.f).pkt (.ofDyad (t ^ Lens.step i)) (2*l.h))

def Pickers (H : Axes R) :=
  ∀ l (δ : ℝ), 0 < δ → δ < 1 → Nonempty (Picker H l δ)

variable {B : Base} {G : Type} [Finite G] {s : Spin}

def newCenter (m : ℕ) (e : Fin s.d → ℤ) (b : Fin s.d → ℝ) :=
  m * ∑ i, e i * b i

/-- Monomial shear in several variables; `ε` bounds both
relative narrowing (up to factor m*w) and extra jet depth. -/
def Shears (H : Axes B.R) (S : SectorRay B G) :=
  ∀ (s : Spin) (m : ℕ) (ε w r : ℝ) (e : Fin s.d → ℤ) (b : Fin s.d → ℝ),
    0 < m → 0 < w → 0 < r → 0 < ε → s.Era ε →
    m*w*ε < 1 → Signed (s := s) e →
    let c := newCenter (s := s) m e b
    let z := s.shelf (H s.A) S b
    let g := (H w).twist S c
    ∃ N : Reg B.R, (1 - m*w*ε) * z.rank ≤ N.b.rank ∧ N.b.rank ≤ z.rank ∧
    ∃ f, (z.tensor (H w).E).Integral (g.tensor N.b) f ∧ f.Epic ∧
      ∀ a, f.push ((s.stamp (H s.A) a).tensor
        ((H w).pkt (.ofDyad ((key e a).val⁻¹ ^ m)) r)) ≤
          ((H w).pkt idSite (r + ε)).tensor ⊤

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
