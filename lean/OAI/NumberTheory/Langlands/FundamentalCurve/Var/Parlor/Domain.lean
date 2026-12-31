module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Clear.Near

/-!
# Lattice domain
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
namespace Parlor
variable [MetricSpace L] [RankMetric L] {β : L}

lemma Clear.lattice (h : P.Clear α) (k : P.Clear β) :
    P.Clear (α ⊓ β) ∧ P.Clear (α ⊔ β) := by
  have f (z) : P.main z (α ⊔ β) ≠ ⊥ ∧ P.main z (α ⊓ β) ≠ ⊥ := by
    rw [← EReal.add_ne_bot_iff]
    exact ((bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr
      ⟨h.finite z,k.finite z⟩)).trans_le ((P.main z).supermod α β)).ne'
  exact ⟨⟨h.seen.inf k.seen,fun z => (f z).2⟩,⟨h.seen.sup k.seen,fun z => (f z).1⟩⟩

lemma Clear.inf (h : P.Clear α) (k : P.Clear β) : P.Clear (α ⊓ β) := (h.lattice k).1
lemma Clear.sup (h : P.Clear α) (k : P.Clear β) : P.Clear (α ⊔ β) := (h.lattice k).2

omit [RankMetric L] in
lemma clear_bot (P : Parlor g V ι E L) : P.Clear ⊥ :=
  ⟨(P.plain_bot).seen, by simp⟩

omit [RankMetric L] in
lemma clear_top (P : Parlor g V ι E L) : P.Clear ⊤ :=
  ⟨(P.plain_top).seen, fun _ => Degree.top_ne_bot _⟩

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable (v : V.Resident)
include v

lemma Clear.supermod (h : P.Clear α) (k : P.Clear β) {Y} (p : M.PSD Y) :
    P.glow Y α + P.glow Y β ≤ P.glow Y (α ⊔ β) + P.glow Y (α ⊓ β) := by
  obtain ⟨x,rfl⟩ := p.sum_squares
  simp only [glow,map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have e := (P.main (x j)).supermod α β
  rwa [h.square v, k.square v, (h.sup k).square v, (h.inf k).square v, ← EReal.coe_add,
    ← EReal.coe_add,EReal.coe_le_coe_iff] at e

variable (P)

lemma form_bot : P.form ⊥ = 0 :=
  P.clear_bot.eq v Matrix.isHermitian_zero (by simp)

lemma form_top : P.form ⊤ = 0 :=
  P.clear_top.eq v Matrix.isHermitian_zero (fun z => by simp [(P.hires z).top])

lemma glow_bot (Y) : P.glow Y ⊥ = 0 := by simp [glow,P.form_bot v]

lemma glow_top (Y) : P.glow Y ⊤ = 0 := by simp [glow,P.form_top v]

lemma usc {Y} (p : M.PSD Y) :
    UpperSemicontinuousOn (P.glow Y) {α | P.Clear α} :=
  fun _ h _ u => eventually_nhdsWithin_iff.mpr (Clear.upper v h p u)

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
