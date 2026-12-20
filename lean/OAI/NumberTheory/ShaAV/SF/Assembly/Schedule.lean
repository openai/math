module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Rounds
public import OAI.NumberTheory.ShaAV.SF.Assembly.MeterAux

/- Modified from ShaFiniteness.Assembly.Schedule; see also credits in ShaFiniteness. -/

/-!
# The switching schedule

Readings at all stages and their endpoint gain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable (c : CodeV u k) (s : Site w B) (l : LayoutV u (WordV u n k))

def endpoint (j : Fin (n+1)) : s.X :=
  dil (normerV u) (s.meter.read (c.tRead l j))

def moving (j : Fin n) (i : Fin (k+1)) : s.X :=
  dil (normerV u) (s.meter.read (c.midRead l j i))

def base (j : Fin (n+1)) : s.X :=
  dil (normerV u) (s.meter.read (c.r l j))

lemma endpoint_add (j) :
    c.endpoint s l j = cadd (c.base s l j) (signalV s l) := by
  unfold endpoint base signalV
  rw [← dil_cadd]
  exact congrArg _ (s.meter.read_prod (c.balanced_t l j))

lemma moving_tail (j i) :
    dist (c.moving s l j i) (trim (c.base s l j.castSucc) (c.moving s l j i)) ≤ tailV u := by
  have joint : s.meter.read (c.midRead l j i) =
      cadd (s.meter.read (c.r l j.castSucc)) (s.meter.read (c.minus l j i)) :=
    s.meter.read_prod (c.balanced_mid l j i)
  unfold moving base
  rw [joint, dil_cadd]
  exact dist_trim_leV s _ (c.balanced_minus l j i)

lemma span : dist (c.endpoint s l (Fin.last n)) (c.endpoint s l 0) = shrinkV u * √n := by
  have refines (x y) (h : c.tRead l (Fin.last n) x = c.tRead l (Fin.last n) y) :
      c.tRead l 0 x = c.tRead l 0 y := by
    simp only [tRead, r, Function.comp_apply, pref_last,
      Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h ⊢
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩
  have card :
      (Nat.card (Pref u n k (Fin.last n) × u.Γ) : ℝ) =
        (Nat.card (Pref u n k 0 × u.Γ) : ℝ) * (Nat.card u.Γ : ℝ)^n := by
    unfold Pref
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Fin.val_last, Fin.val_zero,
      pow_zero, mul_one, Nat.cast_mul, Nat.cast_pow]
    ring
  have h₁ : (Nat.card (Pref u n k 0 × u.Γ) : ℝ) ≠ 0 := by
    exact_mod_cast (c.balanced_t l 0).card_pos.ne'
  have h₂ : (Nat.card u.Γ : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold endpoint
  rw [dist_dil normer_posV.le, normerV, mul_assoc]
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, s.meter.dist_read_sq (c.balanced_t l _) (c.balanced_t l _) refines,
    card, Real.log_mul h₁ (pow_ne_zero _ h₂), Real.log_pow, add_sub_cancel_left, s.normalized,
    inv_pow, Real.sq_sqrt u.g_pos.le, ← ParamV.g, Real.sq_sqrt (by positivity)]
  rw [one_mul, mul_left_comm, inv_mul_cancel₀ u.g_pos.ne', mul_one]

lemma reset (j) :
    cadd (c.moving s l j (Fin.last k)) (signalV s l) = c.endpoint s l j.succ := by
  obtain ⟨e,he⟩ := c.renewal l j
  have joint := (c.balanced_t l j.succ).equiv e
  simp_rw [he] at joint
  have read := s.meter.read_equiv (c.balanced_t l j.succ) e
  simp_rw [he] at read
  rw [s.meter.read_prod joint] at read
  unfold moving signalV endpoint
  rw [← dil_cadd, read]

def schedule : Schedule s.meter (movesV l c.τ) (signalV s l) where
  T := c.endpoint s l
  D := c.moving s l
  A j := c.base s l j.castSucc
  ch_S := (ch_signalV s l).mono (subset_univ _)
  ch_D j i := (s.meter.ch_read (c.balanced_mid l j i) (dependsOn_univ _)).dil _
  start j := by rw [moving, mid_zero, endpoint]
  renew := c.reset s l
  span := by rw [c.span s l]; exact mul_le_of_le_one_left (by positivity) (by money)
  tail_le j i := (c.moving_tail s l j i).trans tail_boundV
  exists_move _ _ _ := range_nonempty _
  step_D j i b g hg := by
    unfold moving
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g
      (c.balanced_mid l _ _) (c.balanced_mid l _ _)
      (c.step_mid l j i b g hg)]
  step_A j i b g hg := by
    unfold base
    rw [Meter.act, gateAct_dil, ← Meter.act, s.meter.act_read g (c.balanced_r l _)
      (c.balanced_r l j.castSucc) (by simp [c.fixed_r l j i b g hg])]

end CodeV
end Assembly
end OAI.NumberTheory.ShaFiniteness
