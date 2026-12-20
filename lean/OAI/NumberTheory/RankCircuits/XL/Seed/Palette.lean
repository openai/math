module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Hum
public import OAI.NumberTheory.RankCircuits.XL.Seed.Density

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology

namespace Hum
variable {K : Type} [Field K] [NumberField K] (χ : Hum K)

lemma tint_mem (J) : χ.tint J ∈ χ.tones := by
  induction J using D.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | neg _ a => rw [map_neg]; exact neg_mem a
  | atom v => rw [atom]; exact ping_tone χ v

def palette : D K →+ χ.tones :=
  χ.tint.codRestrict _ χ.tint_mem

lemma palette_val (J) : (χ.palette J).val = χ.tint J := rfl

end Hum

/-- Weak Artin reciprocity, totally complex fields; XL seam. -/
class Ells : Prop where
  law {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    {χ : Hum K} {S : Finset Nat.Primes} (nonempty : S.Nonempty) (h : χ.On S) :
    IsSmoothQuot (over K S) χ.palette

/-- Density for conjugacy classes in finite quotients when the
field fixed by the cyclic subgroup is totally complex. -/
class Scout : Prop where
  score {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (π : GQ →* G) (lc : IsLocallyConstant π) (surj : Function.Surjective π)
    (g : G) (dark : ∀ x : G, x⁻¹ * π conjInf * x ∉ Subgroup.zpowers g) :
    Score (fun p ↦ ∑ x : G, if x⁻¹ * π (fr p) * x = g then 1 else 0) 1

end OAI.NumberTheory.RankCircuits.XL.Seed
