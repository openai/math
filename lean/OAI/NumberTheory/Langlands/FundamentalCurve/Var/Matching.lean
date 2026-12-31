module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.CovDefs

/-!
# The calibration matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching

open Matrix
variable (M : ModeAlg) {w w' : Ctx Noise}

/-- The fixed-point-free involution. -/
def swap (m : Matching w) : w.pos ≃ w.pos :=
  Matching.rec (motive := fun w _ => w.pos ≃ w.pos)
    (Equiv.refl _)
    (fun _ _ => Equiv.sumComm _ _)
    (fun _ _ => Equiv.sumCongr)
    (fun _ e τ => (e.equiv.symm.trans τ).trans e.equiv)
    m

lemma swap_pair (x y : Noise) : (pair x y).swap = Equiv.sumComm Unit Unit := rfl

lemma swap_join (l : Matching w) (r : Matching w') :
    (l.join r).swap = Equiv.sumCongr l.swap r.swap := rfl

lemma swap_reindex (m : Matching w) (e : w.Iso w') :
    (m.reindex e).swap = (e.equiv.symm.trans m.swap).trans e.equiv := rfl

@[simp]
lemma swap_swap (m : Matching w) (i : w.pos) : m.swap (m.swap i) = i := by
  induction m with
  | unit => cases i
  | pair => cases i <;> rfl
  | join _ _ hl hr =>
    cases i with
    | inl i => exact congrArg Sum.inl (hl i)
    | inr i => exact congrArg Sum.inr (hr i)
  | reindex m e h =>
    rw [swap_reindex]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, h, Equiv.apply_symm_apply]

@[simp]
lemma swap_symm (m : Matching w) : m.swap.symm = m.swap :=
  Equiv.ext fun i => m.swap.injective ((m.swap.apply_symm_apply i).trans (swap_swap ..).symm)
lemma swap_ne (m : Matching w) (i : w.pos) : m.swap i ≠ i := by
  induction m with
  | unit => cases i
  | pair => cases i <;> intro h <;> cases h
  | join _ _ hl hr =>
    cases i with
    | inl i => exact fun h => hl i (Sum.inl.inj h)
    | inr i => exact fun h => hr i (Sum.inr.inj h)
  | reindex m e h => exact fun he => h _ (e.equiv.eq_symm_apply.mpr he)

def J (m : Matching w) : M.Sq w.pos := M.entry m.swap
/-- Passive response block: diagonal `4/3`, crossing `2/3`. -/
def passive (m : Matching w) : M.Sq w.pos :=
  (4/3 : ℝ) • M.eye _ + (2/3 : ℝ) • m.J M

/-- Response. -/
def two (m : Matching w) (X : M.Sq w.pos) : M.Sq (w.pos ⊕ w.pos) :=
  M.attach ((4:ℝ) • M.eye _ - X) (M.eye _) (m.passive M)

/-- Residual after removing the passive block. -/
def one (m : Matching w) (X : M.Sq w.pos) : M.Sq w.pos :=
  (3:ℝ) • M.eye _ - X + (1/2 : ℝ) • m.J M

open Classical in
/-- Central covariance corresponding to the noise labels. -/
def center (w : Ctx Noise) : M.Sq w.pos :=
  diagonal fun i => (3 - (w.lab i).val) • 1

/-- Matrix logarithmic gradient. -/
def price (m : Matching w) (X : M.Sq w.pos) : M.Sq w.pos :=
  (-M.a) • M.inv (m.one M X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Matching
