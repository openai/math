module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic
public import OAI.NumberTheory.Langlands.AG.WeakCone
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Hasse powers: interface

Price guarantee ties the sections to the costs of comparator
determinants along a retained graph over the valuation ring.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG Space _root_.CategoryTheory
open scoped TensorProduct

namespace Action

variable {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}

variable (F : Action s D) (L : s.Lat)

/-- Root class H. -/
def root : ℚ ⊗[ℤ] EPic G :=
  ((p : ℚ)^D / (p^D - 1)) • (F.back L).relPic L

structure Seal (σ : Sig b n) (P : ELine G) (c : ℚ) where
  m : ℕ
  pos : 0 < m
  sec : (P.pow m).val.sheaf.Sec
  inv : (P.pow m).sheaf.InvariantSec sec
  locus : sec.nonvanishing = F.locus L σ
  price (hq : 2 * b + 1 < p^D) {A : CommAlgCat.{0} k} [PerfectRing A p]
      [IsDomain A] [ValuationRing A] (x : X A) (hx : point x ⊥ ∈ F.locus L σ)
      (v : A → ℝ) (hv : Cost v) :
    ∃ r : (F.pair L x).Price σ v, ∀ e : (P.pow m).val.Frame x,
      v (e.coeff (sec.eval x)) = m * (c : ℝ) * r.budget.normal

end Action

class PowersAPI : Prop where
  powers {p : ℕ} [Fact p.Prime] {n b D : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    [RelPicAPI p k]
    {X : Space k} {G : GD X} [PerfectLocal p X] [PerfectLocal p G.arr]
    {s : GhostSystem p G n} {F : Action s D} {L : s.Lat}
    (h : F.Margin L b) (hq : 2 * b < p^D)
    (σ : Sig b n) (hσ : ∀ τ : Sig b n, σ < τ → F.locus L τ = ∅)
    (P : ELine G) (c : ℚ) (hc : 0 < c)
    (hr : (1 : ℚ) ⊗ₜ[ℤ] P.cls = c • F.root L) :
    Nonempty (F.Seal L σ P c)

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
