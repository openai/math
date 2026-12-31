module

public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.ModeIrred

/-!
# Mode algebra from a time mode
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

variable {G : Type} [Group G] [TopologicalSpace G] (p : TimeMode G)
variable {a : ℝ}

abbrev ofTimeMode (ha : 1 ≤ a) : ModeAlg :=
  ⟨p.dim, p.dim_pos, p.alg, a, ha⟩

def piOfTimeMode (ha : 1 ≤ a) (z : TimeGroup G) : (ofTimeMode p ha).Mat :=
  ⟨p.ρ z, p.ρ_mem_alg z⟩

lemma continuous_piOfTimeMode (ha : 1 ≤ a) :
    Continuous (piOfTimeMode p ha) :=
  p.continuous_ρ.subtype_mk _

lemma unit_piOfTimeMode (ha : 1 ≤ a) (z : TimeGroup G) :
    piOfTimeMode p ha z * star (piOfTimeMode p ha z) = 1 :=
  Mat.ext (p.urep.unitary z).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
