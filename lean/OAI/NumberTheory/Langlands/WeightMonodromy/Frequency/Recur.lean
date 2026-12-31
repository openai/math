module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recurrence
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Front
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Mouthpiece
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Desk
import OAI.NumberTheory.Langlands.GField
import OAI.NumberTheory.Langlands.TranslatesBasic

/-!
# The MonicR theorem, via Speaker

Resize to normalized rows over a local field, keeping polynomial growth and
the sharp exponent at one embedding.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Frequency

open Recurrence Filter Polynomial _root_.NumberField Real

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {c : AbsGal ℚ → QpBar ℓ}
  {a : FinPlace ℚ → ℂ} {β : ℝ}

section enlarge
variable {E : Type} [Field E] {q : E →+* QpBar ℓ} {σ : E →+* ℂ}

private lemma nz (h : Input c q σ a β) : c ≠ 0 := by
  rintro rfl
  have en : ∀ᶠ v in cofinite, (0 : ℂ) = 1 * a v := by
    obtain ⟨_,_,_,_,h⟩ := h.arithmetic
    filter_upwards [h] with v hv
    obtain ⟨z,_,e,g,_⟩ := hv
    rw [g, (map_eq_zero q).mp e.symm, map_zero, one_mul]
  obtain ⟨T,ht⟩ := ((h.sharp.rescale one_ne_zero en).lower (β-1) (by linarith)).exists
  simp [PNT.Size.mass, not_lt_of_ge (exp_pos _).le] at ht

attribute [local instance high] IntermediateField.algebra' in
private lemma normal (A : LField) : ∃ B : LField, A ≤ B ∧ IsGalois ℚ B := by
  refine ⟨⟨IntermediateField.normalClosure ℚ A.subfield _, ?_⟩, A.subfield.le_normalClosure, ?_⟩
  · infer_instance
  · exact LField.isGalois_subfield _ |>.mp .mk

variable [NumberField E] (j : E →+* AlgClosure ℚ)

private lemma extend {M : Type} [Field M] [IsAlgClosed M] (r : E →+* M) :
    ∃ τ : AlgClosure ℚ →+* M, ∀ x, τ (j x) = r x :=
  letI := j.toAlgebra
  letI := r.toAlgebra
  haveI : Algebra.IsAlgebraic E (AlgClosure ℚ) :=
    Algebra.IsAlgebraic.extendScalars (algebraMap ℚ E).injective
  let τ : AlgClosure ℚ →ₐ[E] M := IsAlgClosed.lift
  ⟨τ.toRingHom,τ.commutes⟩

private lemma enlarge (h : Input c q σ a β) (hc : FrobeniusFunction c) :
    ∃ (F : LField) (_ : IsGalois ℚ F)
      (i : AlgClosure ℚ →+* QpBar ℓ) (τ : F →+* ℂ),
      Input c (i.comp F.emb) τ a β ∧ Nonempty (LT.Desk c i F) := by
  let j := (IsAlgClosed.lift : E →ₐ[ℚ] AlgClosure ℚ).toRingHom
  obtain ⟨i,hi⟩ := extend j q
  obtain ⟨τ,hτ⟩ := extend j σ
  obtain ⟨A,hA⟩ := eventually_atTop.mp (LT.eventually_desk i hc (nz h))
  obtain ⟨F,hF,gal⟩ := normal (A ⊔ LField.ofEmb j)
  refine ⟨F,gal,i,τ.comp F.emb,
    ⟨h.continuous,h.central,h.unram,?_,h.sharp⟩,hA _ (sup_le_iff.mp hF).1⟩
  let u := LField.mapEmb (sup_le_iff.mp hF).2
  obtain ⟨m,hm,H,hH,h⟩ := h.arithmetic
  refine ⟨m,hm,H,hH,?_⟩
  filter_upwards [h] with v hv
  obtain ⟨z,hz,hg,ha,hτ'⟩ := hv
  refine ⟨u z,?_,by simp [hg,u,hi],by simp [ha,u,hτ],fun η => hτ' (η.comp u)⟩
  simpa using hz.map u.toIntAlgHom

end enlarge

variable {F : LField}
  {i : AlgClosure ℚ →+* QpBar ℓ} (d : LT.Desk c i F)
  {Q : ℤ[X]}

private lemma annihilate {g : AbsGal ℚ} (hk : Kills Q c g) :
    aeval (d.R.act g) Q = 0 := by
  have hrow x l : d.R.gram (d.R.row x) l = d.R.coeff (d.R.frame l * x) := by
    simpa [Rows.col] using d.R.col_apply x⁻¹ l
  apply d.R.row_ext
  intro x
  apply d.R.gram.injective
  funext l
  apply d.j.injective
  simp only [aeval_eq_sum_range, ← map_pow, LinearMap.sum_apply, LinearMap.smul_apply,
    d.R.act_row, LinearMap.zero_apply, map_sum, map_zsmul, map_zero, Finset.sum_apply,
    Pi.smul_apply, Pi.zero_apply, hrow, d.coeff]
  simp only [zsmul_eq_mul]
  simp_rw [mul_left_comm (_ : QpBar ℓ) (i _), ← Finset.mul_sum, ← mul_assoc (d.R.frame _)]
  apply mul_eq_zero_of_right
  refine (Finset.sum_subset Q.supp_subset_range_natDegree_succ ?_).symm.trans (hk _ _)
  intro n _ hn
  simp [notMem_support_iff.mp hn]

private lemma resize {σ : F →+* ℂ} (h : Input c (i.comp F.emb) σ a β) :
    ∃ (m : ℕ) (t : FinPlace ℚ → 𝓞 F),
      (∃ H : ℝ, ∀ᶠ v in cofinite, ∀ τ : F →+* ℂ, ‖τ (t v)‖ ≤ (v.q : ℝ) ^ H) ∧
      Sharp (fun v => σ (t v)) β ∧
      (∀ᶠ v in cofinite, d.c.emb (t v) = m * d.R.coeff v.aFrob) := by
  obtain ⟨m,hm,H,hH,har⟩ := h.arithmetic
  let y : F := m * d.γ
  have sy : σ y ≠ 0 :=
    (_root_.map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast hm.ne') d.nz)
  have he : ∀ᶠ v in cofinite, ∃ t : 𝓞 F,
      (∀ τ : F →+* ℂ, ‖τ t‖ ≤ (v.q : ℝ) ^ (H+1)) ∧
      σ t = σ y * a v ∧ d.c.emb t = m * d.R.coeff v.aFrob := by
    filter_upwards [har,norm_tends.eventually (eventually_ge_atTop (house y * exp H))]
      with v hv hy
    obtain ⟨z,hz,hg,ha,hs⟩ := hv
    refine ⟨⟨y*z,?_⟩,?_,?_,?_⟩
    · change IsIntegral ℤ (_ * _ * _)
      rw [mul_assoc]
      exact d.integral _ _ _ hg hz
    · intro τ
      change ‖τ (y*z)‖ ≤ _
      have ht := (log_le_iff_le_exp (by positivity)).mp (hs τ)
      rw [mul_add,mul_one,exp_add,mul_comm H] at ht
      have pos : 0 < (v.q : ℝ) := (PNT.ideals ℚ).pos v
      rw [map_mul,norm_mul,add_comm,rpow_add pos,rpow_one,rpow_def_of_pos pos]
      refine le_trans (mul_le_mul (norm_embedding_le_house y τ)
        ((le_max_right ..).trans ht) (norm_nonneg _) (house_nonneg _)) ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hy (exp_pos _).le
    · rw [ha,← map_mul]; rfl
    · change d.c.emb (m*d.γ*z) = _
      rw [mul_assoc,map_mul,map_natCast, d.local_eq hg]
  obtain ⟨t,ht⟩ := he.choice
  exact ⟨m,t,⟨_,ht.mono fun _ => And.left⟩,
    h.sharp.rescale sy (ht.mono fun _ h => h.2.1), ht.mono fun _ h => h.2.2⟩

public theorem speak (s : Away.Weights.Speaker) : MonicR := by
  intro ℓ _ c E _ _ q σ a β h r A B he v hv Q hm hq
  have hc := FrobeniusFunction.of_invariant h.continuous h.central (kernel_finite he) h.unram
  obtain ⟨F,inst,i,τ,h',⟨d⟩⟩ := enlarge h hc
  have hk := annihilate d (kernel_kills he h.central hq)
  obtain ⟨m,t,grow,sh,eq⟩ := resize d h'
  exact s d.R (d.finite hc) d.c t τ β grow ⟨sh.upper,sh.lower⟩
    ⟨_, IsUltrametricDist.norm_natCast_le_one .., eq⟩
    v (fun j hj => d.ker _ (hv j hj)) Q hm hk

end OAI.NumberTheory.Langlands.WeightMonodromy.Frequency
