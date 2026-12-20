module
public import OAI.NumberTheory.ShaFiniteness.Initial.Square

/-!
# Joint injectivity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


namespace Cutting

theorem joint (u : Cutting) {n : ℕ} (s : Fin n → Stamp)
    (h : Pairwise (fun i j => (s i).Apart (s j)))
    {w : ℝ} (hw : w = ∑ i, (s i).width)
    (x) (k : ∀ i, (u.band w).ev (s i) x = 0) : x = 0 := by
  let f (i : fixed (Fin n)) : Slot := ★(s i)
  have fi (i) : f (std i) = lip (s i) := by unfold f; standardize; rfl
  have surj (i : fixed (Fin n)) : ∃ a, i = std a :=
    Setup.standard_of_mem Set.finite_univ (by standardize; trivial)
  have live (i) : u.z.Live (f i) := by
    obtain ⟨i,rfl⟩ := surj i; rw [fi]; exact u.lip_live _
  have ap : ∀ i j, i ≠ j → (f i).Apart (f j) := by
    unfold f; standardize; exact fun i j hij => h hij
  have sum : hsum (fun i => (f i).mu) = screen w := by
    have pos : 0 ≤ w := hw ▸ Finset.sum_nonneg (fun i _ => (s i).width_pos.le)
    rw [screen,max_eq_left pos,hw]
    unfold f; standardize; rw [FMeasure.eval_count]; congr; exact Subsingleton.elim ..
  have leg : Legal f := by unfold f; legal
  have g := u.z.ev_pi_inj (u.band w).width leg live ap (by
    rw [Scale.sum_res (by legal) (fun i => by trop [live i]), sum])
  obtain ⟨x,rfl⟩ := (u.band w).link.cold.pin.surjective x
  have : x = 0 := by
    apply g
    ext i
    rw [Hom.eval_pi, Hom.eval_pi]
    obtain ⟨i,rfl⟩ := surj i
    rw [fi]
    apply (u.tile (s i)).cold.pin.injective
    have z := k i
    erw [Strip.ev, RC.Cold.Link.map_pin] at z
    rw [Hom.apply_zero, map_zero]
    exact z
  rw [this,map_zero]

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
