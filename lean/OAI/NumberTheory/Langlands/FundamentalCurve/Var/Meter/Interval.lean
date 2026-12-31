module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
public import OAI.NumberTheory.Langlands.AllLength

/-!
Constant initial windows
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable [Tensor N] {A : Shape}

namespace Meter

variable (L : Meter M P)

/-- Window [0,ℓ] at each pin. -/
abbrev initial (c : Loom P A) (l : ℝ) : Check (cash c) :=
  L.batch c (fun _ => .inr (0,l))

variable [Abel N] [Measured N] {S : Scene P}
variable {L} (v : L.Sound S)
variable {c : Loom P A}

def Covers (L : Meter M P) (c : Loom P A) (l : ℝ) :=
  ∀ i, L.InRange (c.lab i).stamp (.inr (0,l))

include v

lemma initial_nested {l} (h : L.Covers c l) (u : c.pos → ℝ)
    (e : ∀ i, u i ∈ Set.Icc 0 l) :
    ∃ f, (L.initial c l).map ≫ₐ f =
      (L.batch c (fun i => .inr (0,u i))).map := by
  choose g hg using fun i => v.nested (h i) le_rfl (e i).1 (e i).2
  refine ⟨c.shape.map g, ?_⟩
  exact (Shape.map_seq _ _ _).symm.trans (congrArg c.shape.map (funext hg))

variable [TensorMeasured N]

lemma initial_len {l} (h : L.Covers c l) :
    len N (L.initial c l).code = l ^ Fintype.card c.pos := by
  refine (Shape.len_eval ..).trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun i _ => (v.window (h i)).1.trans (sub_zero _))

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
