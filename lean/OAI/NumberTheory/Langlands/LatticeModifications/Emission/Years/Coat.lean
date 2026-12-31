module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EnlargeLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Wardrobe

/-!
# The larger coat
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Filter ArithmeticShtukas.Galley _root_.CategoryTheory DG
open scoped Ac

namespace Years

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I : Type}
  {S : Theme I} {x : Years K S} {U : UFrame I} {a b : x.Layouts}
variable {p : x.Buttons} {s : ℕ → ℕ} {c : Seal.Mode} {F : Face} {m : S.Records}

abbrev wardrobe (a b : x.Layouts) : Wardrobe (x.resize a) :=
  ⟨fun i => ⟨(b i).rolesSeed,(b i).rolesTest,(b i).regionSeed,(b i).regionTest⟩⟩

variable [EnlargeLaw]

theorem Enlarges.loan (h : x.Enlarges U a b p s F m) (c : Seal.Mode) :
    (wardrobe a b).Loan U c F m F m 1 (x.enlarge U a b c F m) := by
  refine ⟨h.toGrowth.includes ..,?_,(h.points c).gen⟩
  rw [F.route_self]
  exact (h.points c).toPassport

theorem Growth.loan (w : x.Growth U a b)
    (i : (x.resize a).Grown U p s F m) (j : (x.resize b).Grown U p s F m)
    (c : Seal.Mode) :
    (wardrobe a b).Loan U c F m F m 1 (x.enlarge U a b c F m) :=
  Enlarges.loan ⟨w,i,j⟩ c

end Years
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
