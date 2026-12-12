module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkGaussET
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkChart
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Specialize
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Matrix
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Coordinate
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Decay
public import OAI.NumberTheory.Transcendence.Deep.Lisse.BaseTransport

/-!
# Vertical period matrix

Statement interface. In a fortified stage, with a length-`l`
period ring at Gauss, we use a matrix taking de Rham columns (in a
basis `e`) to étale columns (in the basis of a trace path). It depends
also on a root choice; in particular this determines where to evaluate
the marking series.

`detect`: linear period identities tested against Tate periods on
Teichmüller fibers using the absolute comparison hold for the vertical
matrix as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel

open MumfordTate.M MeasureET Matrix Arith.Local

def UnramRoot (p : ℕ) {R : Type*} [Monoid R] (x : R) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ Nat.Coprime p n ∧ x ^ n = 1

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I] {K : TraceKit S.base.line S.a}
    {p : ℕ} [Fact p.Prime] {l : ℕ} [NeZero l]

abbrev closedPt (x : Qpbar p) (hx : S.On x) : TracePt S.base.line where
  Ω := Qpbar p
  x := x
  ok := hx.ne_zero

variable (pp : PP) (T : BaseTransport S I K)
    (e : S.C.AffBasis S.r I) (M : Beacon.Model S.beacon ⟨p, Fact.out⟩)

/-- Absolute period matrix at an ordinary p-adic point in the étale
basis of the path. -/
def closedMatrix (x : Qpbar p) (hx : S.On x) (g : K.Arrow (closedPt x hx)) :
    Matrix I I (BDPlus p) :=
  pp.matrix (p := p) (X := S.atPt x) (i := S.r) (fun i => S.specialize x hx (e i))
    (T.basis (y := closedPt x hx) p g)

abbrev closedT (η : Cyclo p qbar) (ι : qbar →+* Qpbar p) : BDPlus p :=
  BPos.t ((η.map ι).integral.map (algebraMap _ _))

structure VGood (P : K.Arrow (.gauss _ p) → PX.XRoot p → Matrix I I (PX.BTGauss p l)) :
    Prop where
  pre (g k xs) :
    P g xs = (T.rhoC k).val.map ((algebraMap ℤ_[p] _).comp (zPr p)) * P (K.pre g k) xs
  bound : ∃ c : ℝ, ∀ g xs i j, ‖P g xs i j‖ ≤ c
  lip : ∃ c : ℝ, ∀ g (xs ys : PX.XRoot p) n, xs.z n = ys.z n →
    ∀ i j, ‖P g xs i j - P g ys i j‖ ≤ c / p ^ n
  gal (σ : PX.C p →ₐ[PX.K p] PX.C p) (hσ : Isometry σ) (g) (xs : PX.XRoot p) :
    P (K.changePt (TracePt.gaussEnd _ σ) g) (xs.map σ.toRingHom (σ.commutes (PX.Xk p))) =
      (P g xs).map (BT.map p l (mapInt σ.toRingHom hσ))
  pole : ∃ b : ℕ, ∀ (h : K.Arrow (.generic _)) (xs : RootsOf p PX.Xd) i j,
    (PX.disc l xs).Pole S.C.d b
      (fun σ => P (K.changePt (TracePt.probe _ σ) h) (σ.roots xs) i j)
  reader (g : K.Arrow (.gauss _ p)) (xs : PX.XRoot p) :
    P g xs *ᵥ (fun i => xs.eval l (PX.eval p (S.series e i))) =
      algebraMap ℤ_[p] _ ∘ T.coord (y := .gauss _ p) p g (S.gaussET (p := ⟨p, Fact.out⟩) M)
  detect (d : I → ℚ) (u : I → ℤ) (η : Cyclo p qbar) (n : ℕ) (c : ℚ_[p]) :
    (∀ (x : Qpbar p), UnramRoot p x → ∀ (hx : S.On x) (g : K.Arrow (closedPt x hx)),
      (algebraMap ℤ _ ∘ u) ⬝ᵥ (closedMatrix pp T e x hx g *ᵥ (algebraMap ℚ _ ∘ d)) =
        algebraMap ℚ_[p] _ c * (closedT η (K.inc g)) ^ n) →
    ∀ g xs, (algebraMap ℤ _ ∘ u) ⬝ᵥ (P g xs *ᵥ (algebraMap ℚ _ ∘ d)) =
      algebraMap ℚ_[p] _ c * (η.map (K.inc g)).t (integers (PX.C p)) l ^ n

def VerticalMatrix : Prop :=
  ∀ {S : Stage} {I : Type} [Fintype I] [DecidableEq I] {K : TraceKit S.base.line S.a}
    (T : BaseTransport S I K) (e : S.C.AffBasis S.r I)
    {p : ℕ} [Fact p.Prime] (M : Beacon.Model S.beacon ⟨p, Fact.out⟩), S.Fortified ⟨p, Fact.out⟩ →
      ∀ (l : ℕ) [NeZero l], ∃ P, VGood (l := l) pp T e M P

end OAI.NumberTheory.Transcendence.Deep.Rel
