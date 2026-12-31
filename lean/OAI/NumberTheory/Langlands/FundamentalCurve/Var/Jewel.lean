module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.BlueprintCore
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge

/-!
# Jewels of a metered scene

Rank formulae on positive definite cores, and exactness at
critical exits of spread packets when their joint residual is
block-diagonal with identical blocks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
  {A w : Shape}

namespace Meter

variable (L : Meter M P)

def rate {ι : Type} (p : ι → Bool) (D : M.Sq ι) : ℝ :=
  L.V.mix M.a p (M.strip D)

def fare (c : Loom P A) (X : M.Sq A.pos) :=
  L.bonuses c * L.rate (L.tags c) (L.sheetOver c X)

variable [Abel N] [Tensor N] (B : Badge P)

def gems (f : w.pos ↪ A.pos) (σ : Equiv.Perm w.pos) (X : M.Sq A.pos) :=
  M.wired σ B.extra - (M.active f)ᴴ * X * M.active f

/-- Relative price for badge overlay in presence also of c. -/
def prize (c : Loom P A) (f : w.pos ↪ A.pos) (σ : Equiv.Perm w.pos)
    (X : M.Sq A.pos) :=
  L.bonuses c * B.scale ^ Fintype.card w.pos *
  L.rate (Sum.elim (fun _ => false) (L.tags c))
    (M.attach (gems B f σ X)
      (-(M.active f)ᴴ * X * L.queries c)
      (L.sheetOver c X))

end Meter

namespace ModeAlg
variable (M : ModeAlg)

open Classical in
def tile (ι : Type) (r : M.Sq Unit) : M.Sq ι :=
  diagonal fun _ => r () ()

end ModeAlg

namespace Meter

variable [Abel N] [Tensor N] [Measured N] [TensorMeasured N]

structure Jewel (L : Meter M P) (S : Scene P) : Prop where
  positive {m : Machine P} : L.Green m → 0 < S.total m
  fare {m : Machine P} (c) : L.Green m →
    S.total (m.take c) = S.total m * L.fare c (L.cov m)
  fare_spread {A : Shape} {c : Loom P A} {X : M.Sq A.pos} :
    L.AllSpread c → M.PD (M.resp X (L.queries c)) →
    L.fare c X = L.bonuses c * M.det (M.resp X (L.queries c))
  rate_single {r : M.Sq Unit} : r.IsHermitian →
    L.rate (fun _ => false) r = max (1 + M.a * (M.tr r - 1)) 0
  rate_lip {ι : Type} [Fintype ι] (p : ι → Bool) :
    LocallyLipschitzOn {x : M.Sq ι | x.IsHermitian} (L.rate p)
  gems {m : Machine P} {B : Badge P} (w : Shape) (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos) :
    B.Sound S L → L.Green m → Function.Involutive σ →
    rk (B.overlay S m w f σ) =
      S.total m * B.scale ^ Fintype.card w.pos *
        L.rate (fun _ => false) (gems B f σ (L.cov m))
  prize {m : Machine P} {B : Badge P} (c) (w : Shape)
      (f : w.pos ↪ m.A.pos) (σ : Equiv.Perm w.pos) :
    B.Sound S L → L.Green m → Function.Involutive σ →
    rk (B.overlay S (m.take c) w f σ) =
      S.total m * L.prize B c f σ (L.cov m)
  critical {m : Machine P} {c : Loom P m.A} {r : M.Sq Unit} :
    L.Green m → L.AllSpread c → Ripe M r →
    M.resp (L.cov m) (L.queries c) = M.tile _ r →
    L.defect S m c (fun _ => .inl r) = 0 ∧
    len N (L.batch c (fun _ => .inl r)).code = L.fare c (L.cov m)

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

