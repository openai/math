module

public import OAI.NumberTheory.Langlands.LatticeModifications.Freeze

/-! # Size and rent -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
namespace Blot

variable (b : Blot S)

def flux (a : ℝ) :=
  a ^ S.clock.totalDim / S.clock.totalDim.factorial / b.jac

lemma rent_eq (a) : b.rent a = b.area * b.flux a := by unfold rent flux; ring

lemma flux_continuous : Continuous b.flux := by unfold flux; fun_prop

lemma flux_nonneg (hw : ∀ i, 0 < b.w i) {x} (hx : 0 ≤ x) : 0 ≤ b.flux x :=
  div_nonneg (by positivity) (b.jac_pos hw).le

lemma flux_mono (hw : ∀ i, 0 < b.w i) {x y} (hx : 0 ≤ x) (le : x ≤ y) :
    b.flux x ≤ b.flux y := by
  unfold flux
  have := b.jac_pos hw
  gcongr

end Blot

namespace Drift.Tray
variable {Y : Wall.Shape (l.roster Unit)} (T : Tray l Y)

def size : ℝ := ∑ j, (T.foot j).area

lemma size_nonneg : 0 ≤ T.size :=
  Finset.sum_nonneg fun _ _ => MeasureTheory.measureReal_nonneg

open Classical in
/-- Amount exempted at just the marked root. -/
def skip (m : T.ι) (x : ℝ) (j : T.ι) : ℝ := if j = m then x else 0


variable {T} [HaveLocale]
lemma Spaced.size_le {M V} (sp : T.Spaced M V) :
    T.size ≤ ∑ y ∈ M, 1 / (l.roster Unit).Haar.real y.stab := by
  let := (l.setting Unit).action
  rw [size,sp.area_sum]
  refine Finset.sum_le_sum (fun y _ => div_le_div_of_nonneg_right ?_ MeasureTheory.measureReal_nonneg)
  let X := (l.setting Unit).plaques
  change X.μ (T.labels y) ≤ 1
  have g := X.alg.compl_mem (T.labels_large y)
  rw [← X.total, ← Set.union_compl_self (T.labels y), X.add (T.labels_large y) g disjoint_compl_right]
  exact le_add_of_nonneg_right (X.nonneg g)

end Drift.Tray
end OAI.NumberTheory.Langlands.LatticeModifications
