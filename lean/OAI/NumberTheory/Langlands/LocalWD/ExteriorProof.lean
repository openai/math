module

public import OAI.NumberTheory.Langlands.LocalWD.GeoCore
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
import OAI.NumberTheory.Langlands.CompoundMatrices

/-!
# Exterior powers

For this manuscript application we need just underlying Weil representations.
So we need not explicitly compute the exterior power of a monodromy operator.
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

open Langlands

open Comparison Module Filter _root_.Matrix Langlands.Matrix Set

section

variable {k S G W : Type} [Field k] [CommRing S] [Algebra k S]
  {m n : Type} [LinearOrder m] [LinearOrder n] [Fintype m] [Fintype n]

private theorem mat_ext [Group G] (X : FRep k G) (b : Basis m k X) (d : ℕ) (g : G) :
    mat S (b.exteriorPower d) (b.exteriorPower d) ((X.exterior d).ρ g) =
      (mat S b b (X.ρ g)).compound d := by
  change (LinearMap.toMatrix _ _ (exteriorPower.map d _)).map _ = _
  rw [LinearMap.toMatrix_exteriorPower_map, ← compound_map]
  rfl

variable [Group G] [Group W]
  (C : Comparison k G W S) (X : FRep k G) (V : FRep k W)

private theorem exterior (b : Basis m k X) (c : Basis n k V)
    (Y : Matrix m n S) (hY : MatInv Y)
    (hs : ∀ᶠ j in C.small, mat S b b (X.ρ (C.τ j)) * Y.map (C.t j) = Y)
    (hw : ∀ w, mat S b b (X.ρ (C.π w)) * Y.map (C.s w) = Y * mat S c c (V.ρ w))
    (d : ℕ) : Nonempty (C.WeilFrame (X.exterior d) (V.exterior d)) :=
  ⟨{
    m := powersetCard m d
    n := powersetCard n d
    b := b.exteriorPower d
    c := c.exteriorPower d
    Y := Y.compound d
    inv := ⟨hY.inv.compound d, by rw [← compound_mul, hY.mul_inv, compound_one],
      by rw [← compound_mul, hY.inv_mul, compound_one]⟩
    smooth := hs.mono fun j hj => by
      rw [mat_ext, ← compound_map, ← compound_mul, hj]
    weil := fun w => by
      rw [mat_ext, ← compound_map, ← compound_mul, hw, compound_mul, mat_ext]
  }⟩

end

theorem Core.exterior [PeriodRings] [LocalWDData]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (QpBar p) S]
    {C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S}
    (B : Core C) {X} (h : FRep.LocalGeometric (p := p) (K := K) X)
    (d : ℕ) (hd : (X.exterior d).LocalGeometric) :
    (X.exterior d).localWD.r.Iso (X.localWD.r.exterior d) := by
  let b := finBasis (QpBar p) X
  let c := finBasis (QpBar p) X.localWD
  let F := (B.frame h).rebase b c
  obtain ⟨E⟩ := LocalWD.exterior C X _ b c F.Y F.inv F.smooth F.weil d
  exact (B.frame hd).toWeilFrame.iso E

end OAI.NumberTheory.Langlands.LocalWD
