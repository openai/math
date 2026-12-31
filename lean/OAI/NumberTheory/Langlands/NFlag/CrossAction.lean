module

public import OAI.NumberTheory.Langlands.NFlag.Cross
public import OAI.NumberTheory.Langlands.NFlag.FlagScale

/-! # Cross estimate for commuting motions -/

public section
namespace OAI.NumberTheory.Langlands.NFlag

variable {C : Ac} [Abel C] {X Y : C} {n t : ℕ} (F G : NFlag n (Sb X))

theorem Close.along (u : IsoA X Y) {F G : NFlag n (Sb X)} (h : F.Close G t) :
    (F.along u).Close (G.along u) t :=
  ⟨fun i => u.hom.push_mono (h.1 i), fun i => u.hom.push_mono (h.2 i)⟩

theorem close_along (u : IsoA X X)
    (h : Loss u.hom F F t) (h' : Loss u.inv F F t) :
    F.Close (F.along u) t := by
  constructor
  · intro j
    simpa [← Mor.seq_push] using u.hom.push_mono (Mor.sends_iff_push.mp (h' j))
  · intro i
    exact Mor.sends_iff_push.mp (h i)

@[simp] theorem along_refl : F.along (.refl X) = F := by
  ext : 1; simp

variable [Measured C]

@[simp] theorem d1_along (u : IsoA X Y) :
    (F.along u).d1 (G.along u) = F.d1 G :=
  ((pairScale_along F G u).d1).trans (one_mul _)

theorem d1_along_trans (u v : IsoA X X) :
    F.d1 (F.along (u.trans v)) ≤ F.d1 (F.along u) + F.d1 (F.along v) := by
  refine (F.d1_triangle (F.along v) _).trans_eq ?_
  rw [← along_seq, d1_along, add_comm]

theorem cross_along (u : IsoA X Y) :
    (F.along u).cross (G.along u) t = F.cross G t := by
  have h := pairScale_along F G u
  have k := pairScale_along F F u
  unfold PairScale at h k
  simp only [cross, deficit, h, k, one_mul]

theorem cross_step (u v : IsoA X X) (ht : 0 < t)
    (symm : v.symm = v) (comm : u.trans v = v.trans u) (loss : Loss v.hom F F t) :
    F.cross (F.along (u.trans v)) t ≤
      F.cross (F.along u) t + 9 * (t : ℝ)^2 * F.d1 (F.along u) := by
  have h := F.close_along v loss (show Loss v.symm.hom F F t by rw [symm]; exact loss)
  have h' := h.along u
  rw [along_seq, ← comm, ← along_seq] at h'
  have m := cross_mixed _ _ _ _ ht h h'
  have e : (F.along v).cross (F.along u) t = F.cross ((F.along u).along v) t := by
    rw [← cross_along _ _ v.symm, along_symm, symm]
  rw [cross_along, e] at m
  rw [← along_seq]
  linarith only [m]

/-- If one can build a motion from m low-loss commuting steps,
second moment displacement is controlled by first moment
displacements with a square-root cost. No tail assumptions. -/
theorem cost_le_d1_chain (u : ℕ → IsoA X X) (h0 : u 0 = .refl X)
    {m : ℕ} (hm : 0 < m) (ht : 0 < t)
    (step : ∀ i < m, ∃ v : IsoA X X, u (i+1) = (u i).trans v ∧ v.symm = v ∧
      (u i).trans v = v.trans (u i) ∧ Loss v.hom F F t)
    {d : ℝ} (hd : ∀ i ≤ m, F.d1 (F.along (u i)) ≤ d) :
    F.cost (F.along (u m)) ≤ 36 * (t * Real.sqrt m) * d := by
  have hh (i) (hi : i ≤ m) :
      F.cross (F.along (u i)) t ≤ 9 * (t:ℝ)^2 * i * d := by
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      obtain ⟨v, e, s, c, l⟩ := step i hi
      rw [e]
      refine (F.cross_step (u i) v ht s c l).trans ?_
      have him : i ≤ m := by omega
      refine (add_le_add (ih him)
        (mul_le_mul_of_nonneg_left (hd i him) (by positivity))).trans_eq ?_
      push_cast
      ring
  have tr : (t:ℝ) ≤ t * Real.sqrt m :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (by exact_mod_cast hm))
  have hr : (1:ℝ) ≤ t * Real.sqrt m := le_trans (by exact_mod_cast ht) tr
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one hr)
  refine (cost_le_cross _ _ (fun i => by rw [(pairScale_along F F _).ge, one_mul]) t hr tr).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (hh m le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left (hd m le_rfl) (by positivity))).trans_eq ?_
  have hs : Real.sqrt m ^ 2 = m := Real.sq_sqrt (by positivity)
  generalize Real.sqrt m = a at hs ⊢
  rw [← hs]
  ring

end OAI.NumberTheory.Langlands.NFlag
