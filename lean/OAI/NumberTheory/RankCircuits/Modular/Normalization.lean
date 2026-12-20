module

public import OAI.NumberTheory.RankCircuits.Modular.Separate

/-!
# Nonzero and normalization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open Filter OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S X Y : Type} [Finite S] [Nonempty S] [Finite X] [Finite Y]
  {L : Layout S X} {M : Layout S Y} {t : X → ℚ} {u : Y → ℚ}

lemma Comparison.ne_zero (h : Comparison L t M u) (ht : t ≠ 0) : u ≠ 0 := by
  let := Fintype.ofFinite Y
  rintro rfl
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ht
  obtain ⟨_,a⟩ := ((Comparison.scalar L t (t x)⁻¹).trans h) 1 Nat.zero_lt_one
  obtain ⟨n,hn,f,_,e⟩ := ((eventually_ge_atTop 1).and a).exists
  have : NeZero n := ⟨by omega⟩
  have hz (y : Fin n → Y) : tpow (0 : Y → ℚ) n y = 0 := by
    simp [NeZero.ne n]
  have hbad : Error 1 1 := by
    simpa only [applyK_eq, hz, mul_zero, Finset.sum_const_zero, sub_zero,
      tpow_apply, mul_inv_cancel₀ (show t x ≠ 0 from hx), Finset.prod_const_one]
      using (e (fun _ => x)).mono (show 1 ≤ 1*n by omega)
  obtain ⟨z,hz⟩ := hbad
  rw [pow_one, abs_le] at hz
  have lo : (0:ℚ) < z := by linarith only [hz]
  have hi : (z:ℚ) < 1 := by linarith only [hz]
  norm_cast at lo hi
  omega

lemma Comparison.zero (L : Layout S X) (M : Layout S Y) (u : Y → ℚ) :
    Comparison L 0 M u := by
  let := Fintype.ofFinite Y
  apply Comparison.of_res
  change M.Res u L (fun _ => 0)
  simpa using Layout.res_kernel u ((M.prod L).pure_const (0 : ℚ))

lemma exists_price (S : Type) [Finite S] [Nonempty S] :
    ∃ (W : Finset S → ℝ) (p : Price W (trivAV ℚ)), Respects p := by
  classical
  have mono {X Y : Type} [Finite X] [Finite Y]
      {L : Layout S X} {M : Layout S Y} {t : X → ℚ} {u : Y → ℚ}
      (h : Comparison L t M u) :
      (if t = 0 then ⊥ else (0 : WithBot ℝ)) ≤ (if u = 0 then ⊥ else 0) := by
    split
    · exact bot_le
    · rename_i ht
      rw [ite_eq_right (h.ne_zero ht)]
  let q : QPrice S (trivAV ℚ) true 1 := {
    val := fun _ t => if t = 0 then ⊥ else 0
    val_eq_bot := by intros; simp
    mono_kernel := fun hf _ h =>
      mono (Comparison.of_res ((Layout.res_iff ..).mpr ⟨_,hf,h⟩))
    val_tmul := by
      intro X Y _ _ L M t u
      rcases eq_or_ne t 0 with rfl | ht
      · rw [show tmul 0 u = (0 : X × Y → ℚ) from funext (by simp)]
        simp
      rcases eq_or_ne u 0 with rfl | hu
      · rw [show tmul t 0 = (0 : X × Y → ℚ) from funext (by simp)]
        simp
      simp [tmul_ne_zero ht hu, ht, hu]
    val_smul := by
      intro X _ L c t
      by_cases h : c = 0
      · simp [h]
      · simp [trivAV_eq_one h, h]
    binary := fun _ _ => ⟨0, by
      intro X _ L _ t u
      rw [WithBot.coe_zero, add_zero]
      by_cases ht : t = 0
      · simp [ht]
      · refine le_trans ?_ (le_max_left ..)
        rw [ite_eq_right ht]
        split <;> simp⟩
  }
  exact ⟨q.width, q.toUnitPrice (trivAV_ultra _), fun h => mono h⟩

lemma normalize (L : Layout S X) (ht : t ≠ 0) :
    ∃ t', (∀ x, Whole (t' x)) ∧ (∃ x, t' x = 1) ∧
      Comparison L t L t' ∧ Comparison L t' L t := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨x₀,hx⟩ := Function.ne_iff.mp ht
  change t x₀ ≠ 0 at hx
  let r x := t x * (t x₀)⁻¹
  obtain ⟨d,hd,clear⟩ := Whole.clear r
  let f (a : ℚ) s x := if L.coord s x = L.coord s x₀ then 1 else a
  let g (a : ℚ) x := ∏ s, f a s x
  have pure (a) : L.Pure (g a) :=
    Layout.pure_prod fun s _ =>
      ((L.at_coord s).then_apply (fun i => if i = L.coord s x₀ then 1 else a)).pure
  have unit : r x₀ * g d x₀ = 1 := by simp [g, f, r, hx]
  refine ⟨fun x => r x * g d x, ?_, ⟨_,unit⟩, ?_, ?_⟩
  · intro x
    dsimp only
    by_cases e : x = x₀
    · rw [e, unit]
      exact Whole.one
    obtain ⟨s,hs⟩ := not_forall.mp (mt L.separate e)
    have hs' : f d s x = d := ite_eq_right (mt (L.coord_eq_iff ..).mp hs)
    dsimp only [g]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ s, hs', ← mul_assoc]
    refine (clear x).mul (Whole.prod fun i _ => ?_)
    unfold f
    split
    · exact Whole.one
    · exact Whole.natCast _
  · refine (Comparison.unscale _ _ (inv_ne_zero hx)).trans (Comparison.of_res ?_)
    have eq : (fun x => r x * g d x * g (d:ℚ)⁻¹ x) = r := by
      funext x
      have h (s) : f d s x * f (d:ℚ)⁻¹ s x = 1 := by
        unfold f
        split
        · simp
        · exact mul_inv_cancel₀ (by positivity)
      rw [mul_assoc]
      simp only [g, ← Finset.prod_mul_distrib, h, Finset.prod_const_one, mul_one]
    exact (congrArg (L.Res (fun x => r x * g d x) L) eq).mp
      (Layout.res_mul _ (pure _))
  · exact (Comparison.of_res (Layout.res_mul r (pure d))).trans
      (Comparison.scalar _ _ _)

end OAI.NumberTheory.RankCircuits.Modular
