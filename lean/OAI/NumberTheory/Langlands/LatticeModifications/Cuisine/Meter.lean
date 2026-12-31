module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Route
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord
public import OAI.NumberTheory.Langlands.AF.Scales

import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# A diagnostic for earned values and carriage

A single scalar difference on meal subobjects. For an assembled quotient,
it is precisely the gap between spreads.
In particular, to transport wage
lengths and share inclusion, we needn't identify the assembled objects
or the earnings cubes, only compare the subobjects *before* spreading.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open scoped Ac

variable {C D H : Ac} [Abel C] [Abel D] [Abel H]
variable [Measured C] [Measured D] [Measured H]
variable {X : C} {Y : D} {L : AF C H} {R : AF D H}
variable {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Terminus

def difference (Ω : Z) (K : Z → Sb X) (S T : Sb X) : ℝ :=
  maskCost Ω K (S ⊔ T) - maskCost Ω K T

variable {Ω : Z} {A : C} {K : Z → Sb X} {μ : Z → ℝ} {b : Z → Mor X A}

theorem difference_left (Ω : Z) (K : Z → Sb X) (S : Sb X) :
    difference Ω K S ⊥ = maskCost Ω K S := by
  have : maskCost Ω K ⊥ = 0 := by
    unfold maskCost
    apply Filter.Tendsto.limUnder_eq
    simp [gap_eq]
  rw [difference, this, sub_zero, sup_bot_eq]


theorem difference_eq [LengthComplete C] (h : Assembly Ω K μ b) (S T : Sb X) :
    difference Ω K S T = gap (spread b S) (spread b T) := by
  rw [difference, h.cost, h.cost, spread_sup, gap_eq]

end Terminus

namespace Tide

variable (hl : L.Scales 1) (hr : R.Scales 1)
variable {i : IsoA (L X) (R Y)} {S T : Sb X} {S' T' : Sb Y}
include hl hr

theorem Paints.diagSup (s : Paints L R i S S') (t : Paints L R i T T') :
    Paints L R i (S ⊔ T) (S' ⊔ T') := by
  rw [Paints, hl.exact.sub_sup, hr.exact.sub_sup, Mor.push_sup, s, t]

theorem Paints.diagRk (s : Paints L R i S S') : rk S = rk S' := by
  change (len C).sb S = (len D).sb S'
  rw [← hl.sb_eq, ← hr.sb_eq, ← s, (len H).sb_push_monic i.hom_monic]

theorem Paints.diagGap (s : Paints L R i S S') (t : Paints L R i T T') :
    gap S T = gap S' T' := by
  rw [gap_eq, gap_eq, (s.diagSup hl hr t).diagRk hl hr, t.diagRk hl hr]

variable (Ω : Z) {K : Z → Sb X} {K' : Z → Sb Y}

theorem Paints.diagCost (s : Paints L R i S S') (k : ∀ z, Paints L R i (K z) (K' z)) :
    maskCost Ω K S = maskCost Ω K' S' := by
  simp [maskCost, s.diagGap hl hr (k _)]

open Terminus

theorem Paints.difference_eq (s : Paints L R i S S') (t : Paints L R i T T')
    (k : ∀ z, Paints L R i (K z) (K' z)) :
    difference Ω K S T = difference Ω K' S' T' := by
  rw [difference, difference, (s.diagSup hl hr t).diagCost hl hr Ω k, t.diagCost hl hr Ω k]

end Tide

namespace Terminus

open Tide

variable (Ω : Z) {K : Z → Sb X} {S T : Sb X}

theorem difference_small (h : len C X = 0) : difference Ω K S T = 0 := by
  have e : (⊤ : Sb X) = ⊥ :=
    (len_faithful C).sb_eq_zero.mp ((len C).sb_top X |>.trans h)
  have st : S ≤ T := le_top.trans (e.le.trans bot_le)
  rw [difference, sup_eq_right.mpr st, sub_self]

theorem difference_iso {X' : C} {K' : Z → Sb X'} {S' T' : Sb X'}
    (i : IsoA X X') (s : i.hom.push S = S') (t : i.hom.push T = T')
    (k : ∀ z, i.hom.push (K z) = K' z) :
    difference Ω K S T = difference Ω K' S' T' := by
  apply Paints.difference_eq (i := i) (AF.scales_id C) (AF.scales_id C) Ω
  · rwa [Paints, AF.id_sub, AF.id_sub]
  · rwa [Paints, AF.id_sub, AF.id_sub]
  · intro z
    rw [Paints, AF.id_sub, AF.id_sub]
    exact k _

end Terminus

namespace Wage

open Terminus
open PIT Supply

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
variable {U : UFrame I} [U.CI] {p : Lamps M} {w : Wage U p Z}
variable {x : Qty} {a : Batch M.N}

theorem Full.difference_value (h : w.Full x a) (Ω : Z) (b : ℚ) :
    difference Ω (w.recipe.k x a) (w.cut x b a) ⊥ = len _ (w.earns Ω x b a) := by
  rw [difference_left, h.earned_length Ω b, share_eq]
  exact (h.choose_spec Ω).cost _

theorem Full.difference_coverage (h : w.Full x a) (Ω : Z) (S T : Sb (meal U p a)) :
    difference Ω (w.recipe.k x a) S T = 0 ↔
      spread (w.recipe.total Ω x a).β S ≤ spread (w.recipe.total Ω x a).β T := by
  rw [difference_eq (h.choose_spec Ω), gap_eq_zero]

end Wage
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
