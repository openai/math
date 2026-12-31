module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Packet

/-!
# A packet per candidate; expected marginals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A : Alphabet} {P : F.Plan A} {δ : ℝ}

variable {κ : Type} [Fintype κ] {W : Screen S} {B : Alphabet}

structure Scope (κ : Type) (P : F.Plan A) (W : Screen S) where
  T (i : P.ι) (a : P.Ω i) : Packet κ (F.slot (P.cell i a)) W

namespace Scope

variable (D : Scope κ P W) (σ : Sampler P δ)

def meter : Meter A W σ.Ω where
  tick f Z i a := (D.T i a.1).tick f (σ.cut i a.1 a.2) Z

def left (w : σ.Sample) : ℝ :=
  ∑ i, (D.T i (w i).1).left (σ.cut i (w i).1 (w i).2)

def leftMass (w : σ.Sample) : ℝ :=
  ∑ i, fraction P i * rk (σ.cut i (w i).1 (w i).2)

def mass : ℝ :=
  ∑ i, (P.law i).expect fun a => (D.T i a).mass

def right (z : W.Cut B) : ℝ :=
  ∑ i, (P.law i).expect fun a => (D.T i a).right z

def mean (Z : W.Flag B) : ℝ :=
  ∑ i, (P.law i).expect fun a => (D.T i a).mean Z

def obj (f : Port A B) (Z : W.Flag B) : ℝ :=
  ∑ i, (P.law i).expect fun a => (D.T i a).trueObj f (P.input i a) Z

theorem right_top : D.right (⊤ : W.Cut B) = D.mass := by
  simp [right, Packet.right_top, mass]

structure Good (δ : ℝ) : Prop where
  small (i a) : (D.T i a).Small δ (fraction P i)
  right_err {B : Alphabet} (z : W.Cut B) : |D.right z - rk z| ≤ δ^4

variable {D}

namespace Good

variable (h : D.Good δ)
include h

theorem mass_err (hr : W.rank = 1) : |D.mass - 1| ≤ δ^4 := by
  simpa [right_top,hr] using h.right_err (⊤ : W.Cut A)

theorem left_err (w : σ.Sample) : |D.left σ w - leftMass σ w| ≤ δ^4 := by
  have e : δ^4 = ∑ i, δ^4 * fraction P i := by rw [← Finset.mul_sum, σ.lot.mass, mul_one]
  unfold left leftMass
  rw [← Finset.sum_sub_distrib,e]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (h.small i _).left _)

theorem blend (f : Port A B) (Z : W.Flag B) (hz : Z.InRange 0 1)
    {N : ℝ} (hn : 0 < N) :
    Blend δ (4*P.M*N) (D.obj f (sign N Z)) ((D.meter σ).expect σ.p f Z)
      (σ.p.expect (D.left σ)) (D.mean Z) D.mass := by
  unfold obj Meter.expect Meter.sum meter left mean mass
  dsimp only
  rw [σ.p.expect_sum, σ.p.expect_sum]
  apply blend_sum
  intro i
  rw [σ.coord i (fun a j => (D.T i a).tick f (σ.cut i a j) Z),
      σ.coord i (fun a j => (D.T i a).left (σ.cut i a j))]
  exact blend_expect _ fun a => (h.small i a).blend (σ.represents i a) f Z hz hn

theorem fair (hr : W.rank = 1)
    (hd : ∀ {B} (Z : W.Flag B), Z.InRange 0 1 → |D.mean Z - Z.mean| ≤ δ^4)
    (Y : σ.Sample → W.Flag A) (hy : ∀ w, (Y w).mean = leftMass σ w) :
    Fair σ.p δ P.M (D.meter σ) Y D.obj := by
  intro B f Z hz N hn
  have hl := expect_abs σ.p (h.left_err σ)
  rw [σ.p.expect_sub, σ.p.expect_const] at hl
  simp_rw [hy]
  exact (h.blend σ f Z hz hn).finish (pow_le_one₀ σ.valid.pos.le σ.valid.lt.le)
    hl (hd Z hz) (h.mass_err hr)

end Good
end Scope
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
