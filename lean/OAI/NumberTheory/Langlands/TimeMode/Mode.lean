module

public import OAI.Analysis.Langlands.Char
public import OAI.NumberTheory.Langlands.CompactURep

/-!
# Pure modes on the time group

A mode `(ρ,t)` corresponds to the **left** representation
`(x,g) ↦ e^{-itx} ρ(g)`. Thus the associated right action is
`(x,g) ↦ e^{itx} ρ(g)⁻¹`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
/-- Frequency and compact type for an irreducible unitary mode. -/
def TimeMode := UDual G × ℝ

namespace TimeMode

open Analysis.Langlands

variable (p : TimeMode G)

@[ext] lemma ext {p q : TimeMode G} (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q :=
  Prod.ext h₁ h₂

/-- The chosen unitary representation with negative exponent. -/
@[instance_reducible]
def urep : URep (TimeGroup G) where
  dim := p.1.dim
  ρ := {
    toFun := fun z => timeChar (-p.2) z.1 • p.1.ρ z.2
    map_one' := by simp
    map_mul' := by
      intro a b
      rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul, smul_mul_assoc, mul_smul_comm,
        mul_smul] }
  continuous_ρ := ((timeChar _).continuous.comp continuous_fst).smul
    (p.1.urep.continuous_ρ.comp continuous_snd)
  unitary := by
    intro z
    obtain ⟨h₁, h₂⟩ := p.1.urep.unitary z.2
    change timeChar _ _ • p.1.ρ _ ∈ unitary _
    constructor <;>
      rw [star_smul, smul_mul_assoc, mul_smul_comm, ← mul_smul, Complex.star_def, conj_timeChar]
    · rw [timeChar_neg_mul, one_smul, h₁]
    · rw [timeChar_mul_neg, one_smul, h₂]

abbrev rep := p.urep.rep
abbrev dim := p.1.dim
abbrev Space := p.1.Space
abbrev ρ : TimeGroup G →* Matrix (Fin p.dim) (Fin p.dim) ℂ := p.urep.ρ
abbrev coeff := p.urep.coeff
abbrev act : TimeGroup G →* Module.End ℂ p.Space := p.urep.act
abbrev isom := p.urep.isom
abbrev char := p.urep.char

lemma ρ_apply (z : TimeGroup G) :
    p.ρ z = timeChar (-p.2) z.1 • p.1.ρ z.2 := rfl

lemma act_apply (z : TimeGroup G) :
    p.act z = timeChar (-p.2) z.1 • p.1.act z.2 :=
  map_smul Matrix.toEuclideanLin _ _

lemma char_apply (z : TimeGroup G) :
    p.char z = timeChar (-p.2) z.1 * p.1.char z.2 :=
  Matrix.trace_smul _ _

end TimeMode

end OAI.NumberTheory.Langlands
