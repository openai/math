module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Pal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hrz
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-! Horizontal exchange correction. Sign: right-hand price *adds* this fee to left. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

namespace Rise

open AG

variable {l : S.Scope p} {I : Type} (g : Rise l I)

abbrev top (_g : Rise l I) : I → Bool := fun _ => true

variable [Fintype I] [DecidableEq I]

@[ext]
structure Dye {O : Layer (g.shape g.base)} (X : Farm O) where
  right : (g.Panel → ℝ) →ₗ[ℝ] VDivR X.param

namespace Dye

variable {g} {O P Q : Layer (g.shape g.base)} {X : Farm O} {Y : Farm P}
  {Z : Farm Q} (D : g.Dye X)

def price : g.Palette →ₗ[ℝ] EPicR X.special.gd :=
  (X.hrz.comp ((g.width _).toLinearMap.comp g.sumPair)) +
    X.cl.comp (D.right.comp (g.half true))

theorem price_def (x) :
    D.price x = X.hrz (g.width _ (g.sumPair x)) + X.cl (D.right (x true)) := rfl

def strip (s : I → Bool) : ((g.shape s).Panel → ℝ) →ₗ[ℝ] EPicR X.special.gd :=
  D.price.comp ((g.strip s).comp (g.width s).symm.toLinearMap)

theorem strip_def (s w) :
    D.strip s w = D.price (g.strip s ((g.width s).symm w)) := rfl

omit [Fintype I] [DecidableEq I] in
theorem half_base (w) : g.strip g.base w true = 0 := by
  funext j
  simp [strip_apply, base]

omit [Fintype I] [DecidableEq I] in
theorem half_top (w) : g.strip g.top w true = w := by
  funext j
  simp [strip_apply, top]

@[simp] theorem strip_base : D.strip g.base = X.hrz := by
  refine LinearMap.ext fun w => ?_
  rw [strip_def, price_def, sumPair_strip, half_base, map_zero, map_zero, add_zero,
    LinearEquiv.apply_symm_apply]

theorem strip_top (w) :
    D.strip g.top (g.width _ w) = X.hrz (g.width _ w) + X.cl (D.right w) := by
  rw [strip_def, price_def, sumPair_strip, half_top, LinearEquiv.symm_apply_apply]

structure Valid : Prop where
  quiet (w) : (∀ j, ¬ (g.y j.1).Ordinary → w j = 0) → D.right w = 0
  weak_ribbon (d i w) :
    g.Prism i d w → D.price (g.ribbon d i w) ∈ X.special.gd.weak

def pull (a : Y.Map X) : g.Dye Y where
  right := a.transplant.fee.comp D.right

theorem pull_right (a : Y.Map X) (w) :
    (D.pull a).right w = a.transplant.fee (D.right w) := rfl

@[simp] theorem pull_refl : D.pull (.refl X) = D := by
  apply Dye.ext
  refine LinearMap.ext fun w => ?_
  rw [pull_right, Farm.Map.transplant_refl]
  rfl

theorem pull_trans (a : Y.Map X) (b : Z.Map Y) :
    (D.pull a).pull b = D.pull (b.trans a) := by
  apply Dye.ext
  refine LinearMap.ext fun w => ?_
  rw [pull_right, pull_right, pull_right, Farm.Map.transplant_trans]
  rfl

theorem pull_price (a : Y.Map X) (h : (1 : ℕ∞) ≤ O.level) (x) :
    (D.pull a).price x = EPicR.pull a.special.gdMap (D.price x) := by
  rw [price_def, price_def, map_add, a.pull_hrz h, pull_right]
  congr 1
  -- `Farm.Map.ok` cl clause, which doesn't require regularity
  change EPicR.pull _ (VDivR.cls (VDivR.pull _ _ _)) =
    EPicR.pull a.special.gdMap (EPicR.pull _ _)
  rw [VDivR.cls_pull, ← EPicR.pull_comp, ← EPicR.pull_comp]
  exact DFunLike.congr_fun (pull_eq_of_arr a.comm.symm a.comm_arr.symm) _

theorem pull_strip (a : Y.Map X) (h : (1 : ℕ∞) ≤ O.level) (s w) :
    (D.pull a).strip s w = EPicR.pull a.special.gdMap (D.strip s w) := D.pull_price a h _

namespace Valid

variable {D} (h : D.Valid)
include h

theorem zero (ho : g.Ordinary) : D.right = 0 := by
  refine LinearMap.ext fun w => ?_
  exact h.quiet _ (fun j hj => False.elim (hj (ho j.1)))

theorem pull (a : Y.Map X) (ho : (1 : ℕ∞) ≤ O.level) : (D.pull a).Valid where
  quiet w hw := by rw [pull_right, h.quiet w hw, map_zero]
  weak_ribbon d i w hw := by
    rw [pull_price D a ho]
    exact GD.weak_pull _ (h.weak_ribbon _ _ _ hw)

theorem weak_of (x) (hx : ∀ i d, g.sectionAt d i x = 0 ∨ g.Prism i d (g.sectionAt d i x)) :
    D.price x ∈ X.special.gd.weak := by
  rw [← g.sum_ribbon x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_sum]
  refine sum_mem fun d _ => ?_
  rcases hx i d with e | hd
  · rw [e, map_zero, map_zero]
    exact zero_mem _
  · exact h.weak_ribbon d i _ hd

theorem weak {x} (hx : g.Bright x) : D.price x ∈ X.special.gd.weak :=
  h.weak_of x fun i => (hx i).1

end Valid
end Dye
end Rise
end OAI.NumberTheory.Langlands.LatticeModifications
