module

public import OAI.NumberTheory.ShaFiniteness.Op.Port
public import OAI.NumberTheory.ShaFiniteness.FS.Branch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Growth Pas

structure Gauge (D : Script) where
  theta : D.K
  unit : ∀ q (v : FinEmb D.K q), ‖v theta‖ = 1
  arch : ∀ v : Arch D.K, ‖v theta‖ ≤ Real.exp 1
  J : ℕˢ
  port : HP D.S (HFin J)
  fits : (J : ℝˢ) ≼ (D.n : ℝˢ)

namespace Gauge

variable {K : Type} [Field K]

def rows (h : K) (J r : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j ↦ h ^ (i.val + r*J) * (i.val + r*J).choose j.val

def inv (h : K) (J : ℕ) : Matrix (Fin J) (Fin J) K :=
  Matrix.of fun i j ↦ (-1)^(i.val - j.val) * i.val.choose j.val * h⁻¹ ^ j.val

variable {D : Script} (g : Gauge D)

def h (σ : D.Br) : D.K := σ⁻¹ g.theta

@[internal] def Gmat (J : ℕˢ) (x : Hy K) (r : ℕˢ) : Op (HFin J) K Gate :=
  Op.ofMatrix ★(rows x J r)

@[internal] def Bmat (J : ℕˢ) (x : Hy K) : Op (HFin J) K Gate :=
  Op.ofMatrix ★(inv x J)

/-- Gauge matrix, row block `r`. -/
def G (r : ℕ) : D.Bop := fun σ ↦
  Op.inflate g.port (Gmat g.J (std (g.h σ)) (std r))

/-- Inverse of the first block. -/
def B : D.Bop := fun σ ↦ Op.inflate g.port (Bmat g.J (std (g.h σ)))

def extra (r : ℕ) : D.Bop := g.G r * g.B

structure OK : Prop where
  Ggood (r : ℕ) : (g.G r).Good
  Gpure (r : ℕ) : (g.G r).Pure
  Bgood : g.B.Good
  Bpure : g.B.Pure
  extraGood (r : ℕ) : (g.extra r).Good
  extraPure (r : ℕ) : (g.extra r).Pure
  GB : g.G 0 * g.B = 1
  BG : g.B * g.G 0 = 1
  cost : (g.G 0).Costs (2 * sts ((g.J : ℝˢ) / D.n))

end Gauge
end OAI.NumberTheory.ShaFiniteness
