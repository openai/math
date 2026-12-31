module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajDefs
public import OAI.NumberTheory.Langlands.Fr.Clear

/-!
# Trajectory gauge and bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Digit Period
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K L : ℝ}

namespace Period

variable {Λ Λ' : Period ι}

lemma Thick.mono (h : Λ.Thick K) (hle : K ≤ L) : Λ.Thick L := by
  obtain ⟨g,hg,h₁,h₂⟩ := h
  exact ⟨g,hg,h₁.trans hle,h₂.trans hle⟩

lemma Thick.nonneg (h : Λ.Thick K) : 0 ≤ K := by
  obtain ⟨g,-,h₁,-⟩ := h
  exact (norm_nonneg _).trans h₁

lemma exists_thick (Λ : Period ι) : ∃ K, Λ.Thick K := by
  obtain ⟨d,h⟩ := Λ.exists_match
  exact ⟨_, _, h.isBasis, le_max_left _ _, le_max_right _ _⟩

private lemma proj_iff (x : ι → ℝ) :
    x ∈ Λ.ml.proj ↔ (x, ()) ∈ Λ.ml := by
  constructor
  · rintro ⟨⟨x,_⟩,hx,rfl⟩
    exact hx
  · intro hx
    exact ⟨_,hx,rfl⟩

lemma Match.thick {d : GL ι ℚ} (h : Λ.Match Λ' d)
    (h₁ : ‖(Λ.trans Λ' d).val‖ ≤ L) (h₂ : ‖((Λ.trans Λ' d)⁻¹).val‖ ≤ L)
    (ht : Λ.Thick K) : Λ'.Thick (L*K) := by
  have hL := (norm_nonneg _).trans h₁
  have hK := ht.nonneg
  obtain ⟨g,hg,h₃,h₄⟩ := ht
  refine ⟨(Λ.trans Λ' d) * g, fun x ↦ ?_, ?_, ?_⟩
  · rw [lin_mul, proj_iff, h.ml, ← proj_iff]
    exact hg x
  · exact (norm_mul_le ..).trans (mul_le_mul h₁ h₃ (norm_nonneg _) hL)
  · rw [_root_.mul_inv_rev, mul_comm L]
    exact (norm_mul_le ..).trans (mul_le_mul h₄ h₂ (norm_nonneg _) hK)

lemma trans_injective (Λ Λ' : Period ι) : Function.Injective (Λ.trans Λ') := by
  intro d d' h
  have he : castQ ℝ d = castQ ℝ d' := mul_left_cancel (mul_right_cancel h)
  ext i j
  exact (algebraMap ℚ ℝ).injective (congrArg (fun g => g.val i j) he)

end Period

namespace Traj

variable {p : Nat.Primes} {T T' T'' : Traj p ι} {D D' : ℝ}
  {d d' : GL ι ℚ} {g g' : GL ι ℝ}

@[simp] lemma shift_zero (T : Traj p ι) : T.shift 0 = T := by simp [shift]

lemma shift_shift (T : Traj p ι) (j k : ℝ) :
    (T.shift j).shift k = T.shift (j+k) := by simp [shift, add_right_comm, ← add_assoc]

lemma Test.mono (h : T.Test D K) (hD : D' ≤ D) (hK : K ≤ L) : T.Test D' L := by
  obtain ⟨_,_,hb,hg,hb'⟩ := h
  exact ⟨_,_,hb.mono hD,hg.mono hK,hb'.mono hK⟩

lemma Bounded.mono (h : T.Bounded K) (hK : K ≤ L) : T.Bounded L := by
  obtain ⟨_,hD,hb⟩ := h
  exact ⟨_,hD,hb.mono le_rfl hK⟩

lemma exists_test (ht : StepOn T.M (slit p)) (D : ℝ) :
    ∃ K, T.Test D K := by
  obtain ⟨n,h⟩ := (Fr.eventually_bounds 1 ht D).exists
  let g := uniform p ι ^ n
  obtain ⟨K,hK⟩ := (T.Λ.atP g⁻¹).exists_thick
  obtain ⟨L,hL⟩ := (T.Λ.atP g).exists_thick
  rw [mul_one, mul_one] at h
  exact ⟨_,_,_,h,hK.mono (le_max_left ..),hL.mono (le_max_right ..)⟩

lemma Warp.mono (h : T.Warp T' d D) (hD : D' ≤ D) : T.Warp T' d D' :=
  ⟨h.away,h.sub.mono hD,h.sup.mono hD⟩

lemma Warp.refl (T : Traj p ι) (D : ℝ) : T.Warp T 1 D := by
  constructor
  · exact Away.refl _
  · simpa using Fr.SubTo.refl _
  · simpa using Fr.SubTo.refl _

lemma Warp.symm (h : T.Warp T' d D) : T'.Warp T d⁻¹ D := by
  constructor
  · exact h.away.symm
  · intro u hu
    simp only [map_inv]
    simpa using (h.sup u hu).left (Fr.rat (castQ _ d))⁻¹
  · intro u hu
    simp only [map_inv]
    simpa using (h.sub u hu).left (Fr.rat (castQ _ d))⁻¹

lemma Warp.trans (h : T.Warp T' d D) (h' : T'.Warp T'' d' D) :
    T.Warp T'' (d' * d) D := by
  constructor
  · exact h'.away.mul h.away
  · intro u hu
    simp only [map_mul, mul_assoc]
    exact ((h.sub u hu).left _).trans (h'.sub u hu)
  · intro u hu
    simp only [map_mul, mul_assoc]
    exact (h'.sup u hu).trans ((h.sup u hu).left _)

lemma Warp.bounds (h : T.Warp T' d D) (hs : StepOn T'.M (slit p))
    {g b} (hb : Fr.Bounds g b T.M D) :
    Fr.Bounds (castQ _ d * g) (castQ _ d * b) T'.M D := by
  refine ⟨hs, lat_mul_le_mul.mpr hb.le, ?_, ?_⟩
  · intro u hu
    rw [map_mul]
    exact ((hb.lower u hu).left _).trans (h.sub u hu)

  · intro u hu
    rw [map_mul]
    exact (h.sup u hu).trans ((hb.upper u hu).left _)

lemma See.mono (h : T.See T' g D) (hD : D' ≤ D) : T.See T' g D' := by
  obtain ⟨_,hw,he⟩ := h
  exact ⟨_,hw.mono hD,he⟩

lemma See.refl (T : Traj p ι) (D : ℝ) : T.See T 1 D :=
  ⟨_,Warp.refl ..,trans_one _⟩

lemma See.symm (h : T.See T' g D) : T'.See T g⁻¹ D := by
  obtain ⟨_,hw,rfl⟩ := h
  exact ⟨_,hw.symm,trans_inv ..⟩

lemma See.trans (h : T.See T' g D) (h' : T'.See T'' g' D) :
    T.See T'' (g' * g) D := by
  obtain ⟨_,hw,rfl⟩ := h
  obtain ⟨_,hw',rfl⟩ := h'
  exact ⟨_,hw.trans hw',trans_mul ..⟩

lemma See.test (h : T.See T' g D) (hs : StepOn T'.M (slit p))
    (h₁ : ‖g.val‖ ≤ L) (h₂ : ‖(g⁻¹).val‖ ≤ L)
    (ht : T.Test D K) : T'.Test D (L*K) := by
  obtain ⟨_,hw,rfl⟩ := h
  obtain ⟨_,_,hb,hg,hb'⟩ := ht
  exact ⟨_,_,hw.bounds hs hb,
    (hw.away.atP rfl).thick h₁ h₂ hg, (hw.away.atP rfl).thick h₁ h₂ hb'⟩

private lemma one_le : ‖(1 : GL ι ℝ).val‖ ≤ 1 := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [show (1 : GL ι ℝ).val = 0 from Subsingleton.elim .., norm_zero]
    exact zero_le_one
  | inr _ => exact norm_one.le

lemma See.test_one (h : T.See T' 1 D) (hs : StepOn T'.M (slit p))
    (ht : T.Test D K) : T'.Test D K := by
  simpa using h.test hs one_le one_le ht

lemma See.bounded (h : T.See T' g D) (hD : 0 < D) (hs : StepOn T'.M (slit p))
    (h₁ : ‖g.val‖ ≤ L) (h₂ : ‖(g⁻¹).val‖ ≤ L)
    (ht : T.Bounded K) : T'.Bounded (L*K) := by
  obtain ⟨d,hd,ht⟩ := ht
  exact ⟨_,lt_min hD hd,(h.mono (min_le_left ..)).test hs h₁ h₂
    (ht.mono (min_le_right ..) le_rfl)⟩

lemma See.bounded_one (h : T.See T' 1 D) (hD : 0 < D) (hs : StepOn T'.M (slit p))
    (ht : T.Bounded K) : T'.Bounded K := by
  simpa using h.bounded hD hs one_le one_le ht

lemma Fully.refl (T : Traj p ι) : T.Fully T 1 := See.refl _

lemma Fully.symm (h : T.Fully T' g) : T'.Fully T g⁻¹ := fun D ↦ (h D).symm

lemma Fully.trans (h : T.Fully T' g) (h' : T'.Fully T'' g') :
    T.Fully T'' (g' * g) := fun D ↦ (h D).trans (h' D)

lemma Fully.exists_warp (h : T.Fully T' g) :
    ∃ d, (∀ D, T.Warp T' d D) ∧ T.Λ.trans T'.Λ d = g := by
  obtain ⟨d,-,he⟩ := h 0
  refine ⟨d,fun D ↦ ?_,he⟩
  obtain ⟨d',hw,he'⟩ := h D
  have : d = d' := Period.trans_injective _ _ (he.trans he'.symm)
  exact this ▸ hw

end Traj
end OAI.NumberTheory.Langlands.LatticeModifications
