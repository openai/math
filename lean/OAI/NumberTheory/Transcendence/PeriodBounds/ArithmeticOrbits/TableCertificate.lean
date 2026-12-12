module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.IndexBounds
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Table certificate

The whole-matrix certificate entails all the vector and linked
certificates by postprocessing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open Filter Matrix

variable {Ω I J : Type} {l : Filter Ω} {k : Ω → ℝ}

lemma IntegralAtTwo.mulVec [Fintype I] {x : I → ℚ_[2]} {A : Matrix J I ℚ_[2]}
    (h : IntegralAtTwo x) (ha : ∀ i j, ‖A i j‖ ≤ 1) : IntegralAtTwo (A *ᵥ x) := by
  intro i
  change ‖∑ j, A i j * x j‖ ≤ 1
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha i j)).trans (h j)

variable [DecidableEq I] [Fintype I] {Γ : Ω → Subgroup (GL I ℚ_[2])}

local notation "σ" => algebraMap ℚ ℚ_[2]

lemma Comb.cert (h : Comb l k (fun n => table (Γ n))) (hk : Tendsto k l atTop)
    (hΓ : ∀ᶠ n in l, Integral (Γ n)) :
    MatrixCert l k Γ where
  mat := h.bounty hk (hΓ.mono fun _ hn _ ⟨g,hg,e⟩ => e ▸ fun _ => hn g hg _ _)
  vec e he := by
    have : Grows l k := ⟨hk⟩
    let A (n : Ω) : Matrix I (I × I) ℚ :=
      of fun i p => if i = p.1 then (e n p.2 : ℚ) else 0
    have hA : SubpowerHeightMatrix l k A := by
      rintro i ⟨a,b⟩
      by_cases eq : i = a
      · simpa [A, eq] using (he b).int
      · simpa [A, eq] using (Cheap.const (l := l) (k := k) 0)
    have hm : Comb l k (fun n => integralVectorOrbit (Γ n) (e n)) := by
      convert h.map hk hA using 1
      ext n : 1
      rw [table, integralVectorOrbit, Set.image_image]
      congr 1
      ext g i
      simp [mulVec, dotProduct, Fintype.sum_prod_type, A, apply_ite, ite_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    apply hm.bounty hk
    filter_upwards [hΓ] with n hn
    rintro _ ⟨g,hg,rfl⟩
    exact IntegralAtTwo.mulVec (fun _ => Padic.norm_int_le_one _) (hn _ hg)

-- Row-major version (with possible transpose + rational coefficients)
-- of Matrix.kronecker_mulVec_vec.
omit [DecidableEq I] in
private lemma vectorizedSandwich (dual : Bool) (P : Matrix I J ℚ) (Q : Matrix J I ℚ) :
    ∃ A : Matrix (J × J) (I × I) ℚ, ∀ M : Matrix I I ℚ_[2],
      A.map σ *ᵥ (fun p => M p.1 p.2) = fun p =>
        (Q.map σ * ((if dual then Mᵀ else M) * P.map σ)) p.1 p.2 := by
  refine ⟨of fun p t => Q p.1 (if dual then t.2 else t.1) *
    P (if dual then t.1 else t.2) p.2, fun M => ?_⟩
  ext p
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, of_apply, map_apply,
    map_mul, mul_apply, Finset.mul_sum]
  cases dual
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_assoc, mul_comm (σ (P _ _))]
    rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_assoc, mul_comm (σ (P _ _))]
    rfl

variable [DecidableEq J] [Fintype J]

lemma Comb.linked (h : Comb l k (fun n => table (Γ n))) (hk : Tendsto k l atTop)
    {dual} {V : Ω → Subgroup (GL J ℚ_[2])} (hV : Linked l dual Γ V) :
    Comb l k (fun n => table (V n)) := by
  obtain ⟨P,Q,-,qp,link⟩ := hV
  obtain ⟨A,hA⟩ := vectorizedSandwich dual P Q
  have : Grows l k := ⟨hk⟩
  let f : GL I ℚ_[2] → GL I ℚ_[2] := fun g => if dual then g⁻¹ else g
  have inv (g) : f (f g) = g := by cases dual <;> simp [f]
  let w (g : GL I ℚ_[2]) := A.map σ *ᵥ (fun p => g.val p.1 p.2)
  have eq (g : GL I ℚ_[2]) (v : GL J ℚ_[2]) (c : ℚ_[2])
      (e : P.map σ * v.val = c • ((if dual then (g⁻¹).valᵀ else g.val) * P.map σ)) :
      c • w (f g) = fun p => v.val p.1 p.2 := by
    unfold w
    rw [hA]
    have ef : (if dual then (f g).valᵀ else (f g).val) =
        (if dual then (g⁻¹).valᵀ else g.val) := by cases dual <;> rfl
    rw [ef]
    have ee := congrArg (fun M => Q.map σ * M) e.symm
    rw [Matrix.mul_smul, ← Matrix.mul_assoc _ _ v.val, ← Matrix.map_mul,
      qp, Matrix.map_one (h₀ := map_zero σ) (h₁ := map_one σ), Matrix.one_mul] at ee
    exact congrArg (fun M : Matrix J J ℚ_[2] => fun p : J × J => M p.1 p.2) ee
  apply (h.map hk (SubpowerHeightMatrix.const A)).congr
  dsimp only at link
  filter_upwards [link] with n t
  have ff (g) (hg : g ∈ Γ n) : f g ∈ Γ n := by
    unfold f
    split <;> simpa using hg
  rw [table, Set.image_image]
  change Submodule.span _ (w '' _) = _
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨v,hv,c,hc,e⟩ := t.left _ (ff _ hg)
    have ne : c ≠ 0 := norm_ne_zero_iff.mp (hc ▸ one_ne_zero)
    rw [← inv g, ← inv_smul_smul₀ ne (w _), eq _ _ _ e]
    apply span_smul
    · exact Submodule.subset_span ⟨v,hv,rfl⟩
    · simp [hc]
  · rw [Submodule.span_le]
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨g,hg,c,hc,e⟩ := t.right _ hv
    change (fun p : J × J => v.val p.1 p.2) ∈ Submodule.span ℤ_[2] _
    rw [← eq _ _ _ e]
    apply span_smul _ hc.le
    exact Submodule.subset_span ⟨_, ff _ hg, rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
