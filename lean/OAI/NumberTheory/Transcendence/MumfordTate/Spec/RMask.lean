module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift

/-!
# Restricting nilpotent orbits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix

variable {r n : Type} [Fintype r] [Fintype n] [DecidableEq n]
  {B : Pairing n} {N : r → Mat n}

omit [DecidableEq n] in
lemma Lowers.push_of_commute {X g : Mat n} {F : Filtration n} (h : Lowers X F)
    (hc : Commute X g) : Lowers X (push g F) := by
  rintro p _ ⟨v, hv, rfl⟩
  change X *ᵥ g *ᵥ v ∈ push g F (p-1)
  rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec]
  exact mulVec_mem_push _ (h p v hv)

lemma Pairing.Logs.atY_atY (h : B.Logs N) (f : Fr n) (y z : r → ℝ) :
    (f.atY N y).atY N z = f.atY N (y + z) := by
  rw [add_comm, Fr.atY, Fr.atY, Fr.atY, Fr.act_act, imVec_add, h.shift_add]

lemma Pairing.Logs.comm_shift (h : B.Logs N) (i : r) (z) : Commute (N i) (shift N z) :=
  (commute_pencil_right N z (h.comm i)).exp_right

variable {f : Fr n} {c : ℝ}

lemma Orbit.lowers_atY (h : Orbit B N f c) (i) (y) : Lowers (N i) (f.atY N y).fil := by
  rw [Fr.fil_atY]
  exact (h.lowers i).push_of_commute (h.toLogs.comm_shift i _)

omit [DecidableEq n] [Fintype n] in
lemma lin_one (N : r → Mat n) : lin N 1 = ∑ i, N i := by
  simp [lin, pencil]

variable [DecidableEq r]

lemma sum_mask {α : Type*} [AddCommMonoid α] (s : Finset r) (u : r → α) :
    ∑ i, mask s u i = ∑ i ∈ s, u i := by simp [mask]

omit [DecidableEq n] [Fintype n] in
lemma pencil_mask (s : Finset r) (N : r → Mat n) (z) :
    pencil (mask s N) z = pencil N (mask s z) := by
  unfold pencil
  exact Finset.sum_congr rfl fun i _ => by by_cases h:i ∈ s <;> simp [mask, h]

omit [DecidableEq n] [Fintype n] in
lemma lin_mask (s : Finset r) (N : r → Mat n) (y) :
    lin (mask s N) y = lin N (mask s y) := by
  rw [lin, pencil_mask, lin]
  congr 1; funext i
  by_cases h:i ∈ s <;> simp [mask, h]

lemma shift_mask (s : Finset r) (N : r → Mat n) (z) :
    shift (mask s N) z = shift N (mask s z) := by rw [shift, pencil_mask, shift]

lemma Fr.atY_mask (s : Finset r) (N : r → Mat n) (f : Fr n) (y) :
    f.atY (mask s N) y = f.atY N (mask s y) := by rw [atY, shift_mask, atY, imVec_mask]

omit [Fintype r] in
lemma Pairing.Logs.mask (h : B.Logs N) (s : Finset r) : B.Logs (mask s N) where
  nil i := by unfold Spec.mask; split; exact h.nil _; exact IsNilpotent.zero
  comm i j := by unfold Spec.mask; split_ifs; exact h.comm i j; all_goals simp [Commute, SemiconjBy]
  skew i := by unfold Spec.mask; split; exact h.skew _; simp [Pairing.Skew]

lemma Orbit.mask (h : Orbit B N f c) (s : Finset r) {y : r → ℝ} (hy : ∀ i ∉ s, c < y i) :
    Orbit B (mask s N) (f.atY N (mask sᶜ y)) c where
  toLogs := h.toLogs.mask _
  valid := h.valid.atY ..
  pos z hz := by
    rw [Fr.atY_mask, h.toLogs.atY_atY]
    refine h.pos _ fun i => ?_
    by_cases hi:i ∈ s
    · simpa [Spec.mask, hi] using hz i
    · simpa [Spec.mask, hi] using hy i hi
  lowers i := by
    by_cases hi:i ∈ s
    · rw [show Spec.mask s N i = N i from ite_eq_left hi]
      exact h.lowers_atY i _
    · rw [show Spec.mask s N i = 0 from ite_eq_right hi]
      intro p v _; rw [zero_mulVec]; exact zero_mem _

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
