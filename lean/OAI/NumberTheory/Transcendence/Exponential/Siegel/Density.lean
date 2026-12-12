module

public import OAI.NumberTheory.Transcendence.Exponential.Siegel.CMAPI
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Rational
import OAI.NumberTheory.Transcendence.Exponential.CM.PosDef
import OAI.NumberTheory.Transcendence.Exponential.CM.Label
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import Mathlib.Analysis.Matrix.PosDef

/-!
# CM density on rational slices

A rational element q as in `exists_commuting_rat` has purely imaginary,
semisimple spectrum. Commutation with the complex structure and the two
positivity conditions together imply that each eigenspace has pure type
determined by the sign of the imaginary part. Use Galois conjugation
to realize these eigenspaces over a CM field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

open Module
open Complex (I)
open scoped ComplexOrder

variable {n : Type*} [Fintype n]

lemma eigenbasis_of_symmetric {M A : Matrix n n ℂ}
    (hm : M.PosDef) (ha : Aᴴ * M = M * A) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℂ (n → ℂ)) (z : Fin d → ℂ), ∀ i, A *ᵥ b i = z i • b i := by
  let := M.toNormedAddCommGroup hm
  let := M.toSeminormedAddCommGroup hm.posSemidef
  let := M.toInnerProductSpace hm.posSemidef
  have hs : LinearMap.IsSymmetric (𝕜 := ℂ) (E := n → ℂ) A.mulVecLin := by
    intro x y
    change (M *ᵥ y) ⬝ᵥ star (A *ᵥ x) = (M *ᵥ A *ᵥ y) ⬝ᵥ star x
    rw [dotProduct_comm, dotProduct_comm (M *ᵥ A *ᵥ y)]
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ha, mulVec_mulVec]
  exact ⟨_, (hs.eigenvectorBasis rfl).toBasis,
    fun i => hs.eigenvalues rfl i, hs.apply_eigenvectorBasis rfl⟩

variable {g : ℕ} {Q c : EndMat g}

local notation "𝓙" => Matrix.J (Fin g) ℝ

lemma eigenbasis_of_positive (hp : (𝓙 * Q).PosDef) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℂ (Idx g → ℂ)) (z : Fin d → ℂ),
      ∀ i, cx Q *ᵥ b i = z i • b i := by
  have hanti := infSp_iff.mp (show InfSp Q from isHermitian_iff_isSymm.mp hp.1)
  have ha : (I • cx Q)ᴴ * cx (𝓙 * Q) = cx (𝓙 * Q) * (I • cx Q) := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, conjTranspose_cx,
      ← cx_mul, ← Matrix.mul_assoc, hanti, Matrix.neg_mul, cx_neg, ← cx_mul]
    simp
  obtain ⟨d, b, z, h⟩ := eigenbasis_of_symmetric ((posDef_map_ofReal_iff _).mpr hp) ha
  refine ⟨d, b, fun i => I⁻¹ * z i, fun i => ?_⟩
  rw [mul_smul, ← h, smul_mulVec, inv_smul_smul₀ Complex.I_ne_zero]

variable {v : Idx g → ℂ} {z : ℂ}

lemma eigen_ratio (hc : Valid c) (hp : (𝓙 * Q).PosDef) (hne : v ≠ 0)
    (hv : cx Q *ᵥ v = z • v) {a : ℂ} (ha : cx c *ᵥ v = a • v) :
    ∃ r : ℝ, 0 < r ∧ z = a * r := by
  let u := star v ⬝ᵥ cx (𝓙 * Q) *ᵥ v
  let t := star v ⬝ᵥ cx (𝓙 * c) *ᵥ v
  have hu : 0 < u := ((posDef_map_ofReal_iff _).mpr hp).dotProduct_mulVec_pos hne
  have ht : 0 < t := ((posDef_map_ofReal_iff _).mpr hc.2).dotProduct_mulVec_pos hne
  have he : z = a * (u / t) := by
    rw [← mul_div_assoc, eq_div_iff ht.ne']
    simp [t, u, cx_mul, ← mulVec_mulVec, hv, ha, mulVec_smul, dotProduct_smul]
    ring
  obtain ⟨hr, hi⟩ := Complex.pos_iff.mp (div_pos hu ht)
  refine ⟨_, hr, he.trans (congrArg (a * ·) (Complex.ext rfl ?_))⟩
  exact hi.symm

lemma eigen_type (hc : Valid c) (hp : (𝓙 * Q).PosDef) (h : Commute c Q)
    (hne : v ≠ 0) (hv : cx Q *ᵥ v = z • v) :
    z.re = 0 ∧ z.im ≠ 0 ∧ cx c *ᵥ v = (if 0 < z.im then I else -I) • v := by
  let a := if 0 < z.im then I else -I
  have ha : a * a = -1 := by unfold a; split <;> simp
  have he : cx c *ᵥ v = a • v := by
    by_contra hf
    let w := cx c *ᵥ v - a • v
    have hw : cx Q *ᵥ w = z • w := by
      unfold w
      rw [mulVec_sub, mulVec_mulVec, ← cx_mul, ← h.eq, cx_mul,
        ← mulVec_mulVec, mulVec_smul, hv, mulVec_smul, smul_sub, smul_comm a z]
    have hw' : cx c *ᵥ w = (-a) • w := by
      unfold w
      rw [mulVec_sub, mulVec_mulVec, ← cx_mul, hc.1, cx_neg, cx_one,
        neg_mulVec, one_mulVec, mulVec_smul, neg_smul, smul_sub, smul_smul, ha, neg_one_smul]
      abel
    obtain ⟨r, hr, he⟩ := eigen_ratio hc hp (sub_ne_zero.mpr hf) hw hw'
    have hi := congrArg Complex.im he
    unfold a at hi
    split at hi <;> simp at hi <;> linarith
  obtain ⟨r, hr, hz⟩ := eigen_ratio hc hp hne hv he
  refine ⟨?_, ?_, he⟩ <;> rw [hz] <;> unfold a <;> split <;> simp [hr.ne']

variable {q : Matrix (Idx g) (Idx g) ℚ}

private lemma cx_rx : cx (rx q) = q.map Rat.cast := by ext; simp [rx, cx]

private lemma mapped_type (hc : Valid c) (hp : (𝓙 * rx q).PosDef)
    (h : Commute c (rx q)) {K : Type} [Field K] [CharZero K] {x : Idx g → K}
    {a : K} (hne : x ≠ 0) (hx : q.map Rat.cast *ᵥ x = a • x) (σ : K →+* ℂ) :
    (σ a).re = 0 ∧ (σ a).im ≠ 0 ∧
      cx c *ᵥ (σ ∘ x) = (if 0 < (σ a).im then I else -I) • (σ ∘ x) := by
  apply eigen_type hc hp h (CMType.comp_ne_zero σ hne)
  have he : cx (rx q) = (q.map Rat.cast).map σ := by
    rw [cx_rx]
    ext; simp
  funext i
  rw [he, ← σ.map_mulVec, hx]
  simp

private lemma pure_eigen (hc : Valid c) (hp : (𝓙 * rx q).PosDef)
    (h : Commute c (rx q)) {K : Type} [Field K] [CharZero K] {x : Idx g → K}
    {a : K} (hne : x ≠ 0) (hx : q.map Rat.cast *ᵥ x = a • x) :
    ∃ p : CMType K, p.Pure c x := by
  have ht := mapped_type hc hp h hne hx
  have hs (σ : K →+* ℂ) : 0 < (star σ a).im ↔ ¬0 < (σ a).im := by
    rw [show (star σ a).im = -(σ a).im from rfl, neg_pos, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (ht σ).2.1⟩
  let p : CMType K := ⟨{σ | 0 < (σ a).im}, hs⟩
  refine ⟨p, fun σ => ?_⟩
  simpa [p, CMType.weight] using (ht σ).2.2

private lemma cmClosure_eigen (hc : Valid c) (hp : (𝓙 * rx q).PosDef)
    (h : Commute c (rx q)) (hne : v ≠ 0) (hv : cx (rx q) *ᵥ v = z • v) :
    z ∈ cmClosure := by
  have hz := (eigen_type hc hp h hne hv).1
  rw [cx_rx] at hv
  have hi (σ : ℂ ≃+* ℂ) : (σ z).re = 0 :=
    (mapped_type hc hp h hne hv σ.toRingHom).1
  apply mem_cmClosure_of_imaginary galRes_surjective _ _ hi
  by_contra ht
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_transcendental ht (y := z + 1)
    (fun h' => ht (by simpa using h'.sub isAlgebraic_one))
  have : (σ z).re = 0 := hi σ.toRingEquiv
  simp [hσ, hz] at this

lemma eigen_descent {K E : Type*} [Field K] [Field E] [Algebra K E]
    {A : Matrix n n K} {a : K} {V : Submodule E (n → E)}
    (h : ∀ x, x ≠ 0 → A *ᵥ x = a • x → algebraMap K E ∘ x ∈ V)
    {x : n → E} (hx : A.map (algebraMap K E) *ᵥ x = algebraMap K E a • x) :
    x ∈ V := by
  obtain ⟨d, b, f, he⟩ := finite_coords (K := K) x
  have hv : ∑ i, b i • (algebraMap K E ∘ (f i ∘ x)) = x := by
    funext j
    simpa [Finset.sum_apply, Algebra.smul_def, smul_eq_mul, mul_comm] using he j
  rw [← hv]
  refine V.sum_mem (fun i _ => V.smul_mem _ ?_)
  by_cases hi : f i ∘ x = 0
  · have : algebraMap K E ∘ (f i ∘ x) = 0 := by rw [hi]; ext; simp
    exact this.symm ▸ V.zero_mem
  apply h _ hi
  funext j
  have := congrArg (f i) (congrFun hx j)
  simpa [mulVec, dotProduct, smul_eq_mul, ← Algebra.smul_def] using this

/-- CM criterion via a commuting rational matrix. -/
lemma IsSiegel.isCMPoint {τ : Mat g} (ht : IsSiegel τ)
    (hp : (𝓙 * q.map Rat.cast).PosDef) (h : Commute (C τ) (q.map Rat.cast)) :
    IsCMPoint τ := by
  classical
  obtain ⟨d, b, z, hb⟩ := eigenbasis_of_positive hp
  have hz (i) := cmClosure_eigen ht.valid hp h (b.ne_zero i) (hb i)
  obtain ⟨G, hG⟩ := GiantField.exists_mem_finset (Finset.univ.image z) (by
    intro _ hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hz i)
  refine ⟨G.K, G.nf, G.cm, ⟨⟩, ?_⟩
  refine top_unique (b.span_eq.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  let a : G.K := ⟨z i, hG _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  change b i ∈ Submodule.span _ _
  apply eigen_descent (A := q.map Rat.cast) (a := a)
  · intro x hne hx
    obtain ⟨p, hpure⟩ := pure_eigen ht.valid hp h hne hx
    exact Submodule.subset_span ⟨p, x, algebraMap G.K ℂ, hpure, rfl⟩
  · have he : (q.map Rat.cast).map (algebraMap G.K ℂ) = cx (rx q) := by
      rw [cx_rx]
      ext; simp
    rw [he]
    exact hb i

theorem CMDensity.assemblyStep : CMDensity where
  density D := by
    intro τ h
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨z, hz, ht, q, hc, hp⟩ := exists_commuting_rat h hU
    exact ⟨z, hz, ht, ht.1.isCMPoint hp hc⟩

end OAI.NumberTheory.Transcendence.Exponential.Siegel
