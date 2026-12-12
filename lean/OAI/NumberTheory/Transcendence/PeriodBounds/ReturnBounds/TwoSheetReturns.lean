module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns

/-!
# Two sheets: the combined result

`Launch` starts scales K from W, x and the transcendental
coordinate, getting the pair (marked coherently). `Fly`
is a client theorem: it starts from any such data and delivers
the estimates at scale k. This also gives a convenient
specification for applications which only mention k:
the pair sequence and the estimates as in `Trail`.
The stand-alone statements (gap; finding coarse sheet;
elevating both sheets to a spreading; returns)
are proved in more generality.

Credits as in ReturnBounds.Window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems Filter

variable {ι σ : Type} [Fintype ι] [Fintype σ]
variable {W : Hall} {g : ι → W.A} {idx : σ → ι}

/-- The two sheets. -/
structure Couple (W : Hall) (g : ι → W.A) (idx : σ → ι)
    extends Pair W σ where
  e : Equations idx
  base : BaseComponent g e pass.toHom
  fine_on : link.fine.surface.On (pass.ψ ∘ g ∘ idx)
  coarse_on : link.coarse.surface.On (pass.ψ ∘ g ∘ idx)
  center : link.fine.center = W.a ∘ g ∘ idx

namespace Couple

variable (c : Couple W g idx)

def b : ι → c.Z.A := c.pass.ψ ∘ g

structure Cheap (q : ℝ) : Prop where
  bounded : c.e.Bounded q
  field : (c.degree : ℝ) ≤ q
  gaussian : Gaussian q c.link.coarse.center c.link.coarse.r

def fineB (z : σ → ℂ) : ι → ℂ :=
  c.link.fine.surface.pt z ∘ c.b

def Near (err : ℝ) : Prop :=
  ∀ z ∈ c.link.fine.disk, ‖c.fineB z - W.a ∘ g‖ ≤ err

/-- Gap estimates with cutoff q. -/
structure Gap (k γ q : ℝ) : Prop where
  root (P : MvPolynomial (Option σ) ℂ) (hp : LowPoly q P) (hne : P ≠ 0)
      (A : σ → ℂ) (hA : A ∈ c.link.fine.disk) (t : ℂ) (ht : t ≠ 0)
      (hz : MvPolynomial.eval (fun j => Option.elim j t A) P = 0) :
    Real.exp (-(k ^ γ)) ≤ ‖t‖
  value (P : MvPolynomial ι ℂ) (hp : LowPoly q P)
      (A : σ → ℂ) (hA : A ∈ c.link.fine.disk) :
    MvPolynomial.eval (c.fineB A) P = 0 ∨
      Real.exp (-(k ^ γ)) ≤ ‖MvPolynomial.eval (c.fineB A) P‖

end Couple

/-- Sequence as in the two sheets part of §4,
with scales K. Statements unchanged upon restriction to tails
or subsequences. -/
structure Course (c : ℕ → Couple W g idx)
    (K : Stage) (κ η : ℝ) : Prop where
  gen : Generates W g
  inj : Function.Injective idx
  closing : Pair.Closing (fun n => (c n).toPair)
  cheap : ∃ q : ℕ → ℝ, K.Little q ∧ ∀ n, (c n).Cheap (q n)
  precision : ∃ err : ℕ → ℝ, K.Faint err ∧ ∀ n, (c n).Near (err n)
  radius (n) : (c n).link.fine.r = Real.exp (-(K.k n))
  κ_mem : κ ∈ Set.Ioo (0 : ℝ) 1
  η_mem : η ∈ Set.Ioo (0 : ℝ) 1
  separates (n) : Separates (W.a ∘ g ∘ idx) κ (K.k n)
  fine (n) : Fine (c n).link.fine.disk η (K.k n)

/-- Starting with any specified coordinate. Also records
the stronger packet bounds at those scales. -/
def Launch : Prop :=
  ∀ (W : Hall) (ι : Type) [Fintype ι] (g : ι → W.A), Generates W g →
    ∀ i, Transcendental ℚ (W.a (g i)) →
      ∃ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i ∧
        ∃ (c : ℕ → Couple W g idx) (K : Stage) (κ η : ℝ),
          Course c K κ η ∧ K.Dyadic ∧ StrictMono K.k ∧
          ∀ n, ∃ ρ ∈ Set.Ioc (0 : ℝ) 1,
            Packets (c n).link.fine.disk (K.k n ^ (1 - η) * ρ) ρ

/-- Data at the final scale k. -/
structure Trail (c : ℕ → Couple W g idx) (k : Stage) (γ α : ℝ) : Prop where
  gen : Generates W g
  inj : Function.Injective idx
  closing : Pair.Closing (fun n => (c n).toPair)
  cheap : ∃ q : ℕ → ℝ, k.Little q ∧ ∀ n, (c n).Cheap (q n) ∧ (c n).e.Costs (q n)
  integer (n) : ∃ m : ℕ, k.k n = ↑m
  precision (r : ℝ) : ∀ᶠ n in atTop, (c n).Near (Real.exp (-(r * k.k n)))
  γ_mem : γ ∈ Set.Ioo (0 : ℝ) 1
  α_mem : α ∈ Set.Ioo (0 : ℝ) 1
  gap (q : ℕ → ℝ) (hq : k.Little q) :
    ∀ᶠ n in atTop, (c n).Gap (k.k n) γ (q n)
  offers {H : Hall} (w : Widen H W) {τ : Type} [Fintype τ] (h : τ → H.A)
      (q : ℕ → ℝ) (hq : k.Little q) :
    ∃ r : ℕ → ℝ, k.Little r ∧
      ∀ᶠ n in atTop, ∀ p : Pair H σ, p.LiftOf w (c n).toPair →
        (p.degree : ℝ) ≤ q n →
        p.link.fine.Offers p.pass h (FineCost (k.k n) α) ∧
        p.link.coarse.Offers p.pass h (CoarseCost (r n))

/-- From any course to such data, with any allowed choices
of exponents. -/
def Fly : Prop :=
  ∀ {ι σ : Type} [Fintype ι] [Fintype σ] [Nonempty σ] {W : Hall}
    {g : ι → W.A} {idx : σ → ι}
    {c : ℕ → Couple W g idx} {K : Stage} {κ η : ℝ},
    Course c K κ η →
    ∀ lam ∈ Set.Ioo (max (1 - κ) (1 - η)) 1, ∀ γ ∈ Set.Ioo ((1 - κ)/lam) 1,
      ∀ α ∈ Set.Ioo ((1 - η)/lam) 1,
        ∃ k : Stage, (∀ n, k.k n = decimate (K.k n) lam) ∧ Trail c k γ α

/-- Existence version at the scale k, useful for applications. -/
def Trails : Prop :=
  ∀ {W : Hall} {ι : Type} [Fintype ι] {g : ι → W.A}, Generates W g →
    ∀ i, Transcendental ℚ (W.a (g i)) →
      ∃ (m : ℕ) (idx : Fin (m+1) → ι), idx 0 = i ∧
        ∃ (c : ℕ → Couple W g idx) (k : Stage) (γ α : ℝ), Trail c k γ α

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
