module

public import OAI.NumberTheory.RankCircuits.MNP
public import OAI.NumberTheory.RankCircuits.Modular.Cost
public import OAI.NumberTheory.RankCircuits.QPrice.Nonarch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Separation by modular prices

Strict upper bounds against all modular prices imply comparison to a
power of the fixed order unit (on corresponding powers).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

variable {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y]
  {L : Layout S X} {M : Layout S Y} {t : X → ℚ} {u : Y → ℚ}

namespace Separation.Point

variable (p : Point S)

lemma eq_zero (x) : p.q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hn
    have := p.mono (Pre.res (Obj.Res.one hn))
    rw [map_one, h] at this
    exact one_pos.not_ge this
  · rintro rfl
    exact p.zero

lemma log_le (h : Comparison L t M u) :
    logBot (p.q (item L t)) ≤ logBot (p.q (item M u)) :=
  logBot_mono (p.nonneg _) (p.mono (Pre.item_iff.mpr h))

lemma log_smul (L : Layout S X) (c : ℚ) (t : X → ℚ) :
    logBot (p.q (item L (c • t))) =
      logBot (trivAV ℚ c) + logBot (p.q (item L t)) := by
  by_cases hc : c = 0
  · subst c
    rw [zero_smul, show item L 0 = 0 from Raw.obj_zero.mpr rfl, p.zero, map_zero]
    simp
  rw [trivAV_eq_one hc, logBot_one, zero_add,
    show c • t = fun x => t x * c from funext (fun _ => mul_comm ..)]
  exact le_antisymm (p.log_le (Comparison.scalar _ _ _))
    (p.log_le (Comparison.unscale _ _ hc))

def generalized : QPrice S (trivAV ℚ) true 1 where
  val L t := logBot (p.q (item L t))
  val_eq_bot := logBot_eq_bot.trans ((p.eq_zero _).trans Raw.obj_zero)
  val_tmul L M t u := by rw [← item_mul, map_mul, logBot_mul]
  val_smul L c t := by rw [scaleBot_one]; exact p.log_smul L c t
  mono_kernel hf _ h :=
    p.log_le (Comparison.of_res ((Layout.res_iff ..).mpr ⟨_,hf,h⟩))
  binary _ _ := by
    refine ⟨Real.log 4, ?_⟩
    intro X _ L _ t u
    apply (logBot_mono (p.nonneg _) (p.binary L t u)).trans
    rw [logBot_mul, logBot_of_ne_zero (by norm_num : (4:ℝ) ≠ 0), add_comm]
    refine add_le_add ?_ le_rfl
    rcases max_choice (p.q (item L t)) (p.q (item L u)) with h | h
    · rw [h]; exact le_max_left _ _
    · rw [h]; exact le_max_right _ _

def price : Price p.generalized.width (trivAV ℚ) :=
  p.generalized.toUnitPrice (trivAV_ultra _)

lemma respects : Respects p.price := fun h => p.log_le h

end Separation.Point
open Separation

/-- Let u be an integral supply with a unit entry that can supply a shared
bit. If every modular price that prices u at most ln(2) prices t strictly
below k·ln(2), then t^n is comparable to u^(k n) for every sufficiently
large n. -/

theorem comparison_of_prices
    (hu : ∀ y, Whole (u y)) (hunit : ∃ y, u y = 1)
    (hlabel : M.Res u (Layout.shared id Bool) (shared S Bool ℚ))
    {k : ℕ} (hk : 0 < k)
    (h : ∀ {W : Finset S → ℝ} (p : Price W (trivAV ℚ)), Respects p →
      p.val M u ≤ ↑(Real.log 2) → p.val L t < ↑(k * Real.log 2)) :
    ∀ᶠ n : ℕ in atTop, Comparison (L.pow n) (tpow t n)
      (M.pow (k*n)) (tpow u (k*n)) := by
  let d : UnitData S := ⟨Raw.of M u, hu, hunit, hlabel⟩
  rcases separate d (Raw.of L t).obj hk with good | ⟨p,pu,pt⟩
  · refine good.mono fun n hn => ?_
    rw [← Raw.power_obj, ← Raw.power_obj, Pre.obj] at hn
    exact hn
  have bu : p.price.val M u ≤ ↑(Real.log 2) := by
    rw [← logBot_of_ne_zero (by norm_num : (2:ℝ) ≠ 0)]
    exact logBot_mono (p.nonneg _) pu
  have bad := h p.price p.respects bu
  rw [← Real.log_pow, ← logBot_of_ne_zero (by positivity : (2:ℝ) ^ k ≠ 0)] at bad
  exact False.elim (bad.not_ge (logBot_mono (by positivity) pt))

end OAI.NumberTheory.RankCircuits.Modular
