module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Tensor
public import OAI.NumberTheory.Transcendence.Exponential.CM.Transport

/-!
# Level-three trick in a polarized deformation

An arithmetic tensor which transforms purely at all embeddings across a
connected component of markings is fixed by monodromy. We prove the linear
algebra part. The level-three argument is direct: on a positive definite
isometric subspace, a nonfixed integral vector x gives a smaller such vector
`(Mx-x)/3`. No finite-orbit analysis needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre
open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n]

private def q (H : Matrix n n ℂ) (v : n → ℂ) : ℝ :=
  (star v ⬝ᵥ H *ᵥ v).re

variable {H : Matrix n n ℂ}

private lemma q_pos (h : H.PosDef) {x} (ne : x ≠ 0) : 0 < q H x :=
  (Complex.lt_def.mp (h.dotProduct_mulVec_pos ne)).1

private lemma q_smul (H : Matrix n n ℂ) (c : ℝ) (x : n → ℂ) :
    q H ((c : ℂ) • x) = c^2 * q H x := by
  rw [q, q, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul]
  simp [sq, mul_assoc]

private lemma q_bound (h : H.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ q H x := by
  have hc : Continuous (q H) := by unfold q; fun_prop
  obtain ⟨c, pos, le⟩ := (isCompact_sphere (0 : n → ℂ) 1).exists_forall_le' hc.continuousOn
    (fun x hx => q_pos h (by rintro rfl; simp at hx))
  refine ⟨c, pos, fun x => ?_⟩
  by_cases ne : x = 0
  · simp [ne, q]
  have hx := le ((↑(‖x‖⁻¹) : ℂ) • x)
    (by rw [Metric.mem_sphere, dist_zero_right, Complex.ofReal_inv]; exact norm_smul_inv_norm ne)
  rwa [q_smul, inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm _ c] at hx

private lemma q_small (h : H.PosDef) (P : (n → ℂ) → Prop)
    (h0 : ¬P 0)
    (hex : ∃ x : n → ℤ, P (Int.cast ∘ x)) :
    ∃ x : n → ℤ, P (Int.cast ∘ x) ∧
      ∀ z : n → ℤ, P (Int.cast ∘ z) → q H (Int.cast ∘ x) < 2 * q H (Int.cast ∘ z) := by
  let S := (fun x => q H (Int.cast ∘ x)) '' {x : n → ℤ | P (Int.cast ∘ x)}
  have hn : S.Nonempty := Set.Nonempty.image _ hex
  obtain ⟨c, hc, hc'⟩ := q_bound h
  have hl : c ∈ lowerBounds S := by
    rintro _ ⟨x, hx : P _, rfl⟩
    have : x ≠ 0 := by
      rintro rfl
      exact h0 (by convert hx; ext; simp)
    obtain ⟨i, hi : x i ≠ 0⟩ := not_forall.mp (mt funext this)
    have : 1 ≤ ‖Int.cast (R := ℂ) ∘ x‖ := by
      apply le_trans _ (norm_le_pi_norm _ i)
      rw [Function.comp_apply, Complex.norm_intCast]
      exact_mod_cast (show (1 : ℤ) ≤ |x i| by have := abs_pos.mpr hi; omega)
    exact le_trans (le_mul_of_one_le_right hc.le (one_le_pow₀ this)) (hc' _)
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := exists_lt_of_csInf_lt hn (show sInf S < 2 * sInf S by
    have := le_csInf hn (fun _ ha => hl ha); linarith)
  refine ⟨x, hx, fun z hz => hx'.trans_le ?_⟩
  gcongr; exact csInf_le ⟨_, hl⟩ ⟨z, hz, rfl⟩

private lemma q_sub_le (h : H.PosDef) (x y : n → ℂ) :
    q H (x - y) ≤ 2 * (q H x + q H y) := by
  have he : 0 ≤ q H (x + y) := by
    by_cases hz : x + y = 0
    · simp [hz, q]
    · exact (q_pos h hz).le
  rw [q, star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add] at he
  rw [q, q, q, star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub, dotProduct_sub]
  simp only [Complex.add_re, Complex.sub_re] at he ⊢
  linarith

variable [DecidableEq n]

private lemma diff_lift (U : Matrix n n ℤ)
    (h3 : U.map (Int.castRingHom (ZMod 3)) = 1)
    (x : n → ℤ) :
    ∃ z : n → ℤ,
      U.map (Int.castRingHom ℂ) *ᵥ (Int.cast ∘ x) - (Int.cast ∘ x)
      = (3 : ℂ) • (Int.cast ∘ z) := by
  have hz (i) : (3 : ℤ) ∣ ((U *ᵥ x) i - x i) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    change (Int.castRingHom (ZMod 3)) _ = _
    rw [map_sub, RingHom.map_mulVec, h3, one_mulVec, Function.comp_apply, sub_self]
  choose z hz using hz
  refine ⟨z, funext fun i => ?_⟩
  have := congrArg (Int.castRingHom ℂ) (hz i)
  rw [map_sub, RingHom.map_mulVec, map_mul, map_ofNat] at this
  exact this

/-- A subspace stable under an integral matrix U, on which it preserves
a positive definite Hermitian matrix H. -/
structure StableIsometry (S : Submodule ℂ (n → ℂ)) (H : Matrix n n ℂ)
    (U : Matrix n n ℤ) : Prop where
  stable {v} : v ∈ S → U.map (Int.castRingHom ℂ) *ᵥ v ∈ S
  pos : H.PosDef
  pair {v w} : v ∈ S → w ∈ S →
    star (U.map (Int.castRingHom ℂ) *ᵥ v) ⬝ᵥ H *ᵥ U.map (Int.castRingHom ℂ) *ᵥ w =
      star v ⬝ᵥ H *ᵥ w

namespace StableIsometry

variable {S : Submodule ℂ (n → ℂ)} {U : Matrix n n ℤ}

theorem fixes_int (h : StableIsometry S H U) (h3 : U.map (Int.castRingHom (ZMod 3)) = 1)
    (x₀ : n → ℤ) (hx₀ : Int.cast ∘ x₀ ∈ S) :
    U.map (Int.castRingHom ℂ) *ᵥ (Int.cast ∘ x₀) = (Int.cast ∘ x₀) := by
  by_contra ne₀
  let M := U.map (Int.castRingHom ℂ)
  obtain ⟨x, ⟨hx, ne⟩, min⟩ := q_small h.pos (fun v => v ∈ S ∧ M *ᵥ v ≠ v)
    (fun hn => hn.2 (mulVec_zero _)) ⟨x₀, hx₀, ne₀⟩
  obtain ⟨z, ez⟩ := diff_lift U h3 x
  have nz3 : (3 : ℂ) ≠ 0 := by norm_num
  have hz : Int.cast ∘ z ∈ S := by
    rw [← S.smul_mem_iff nz3, ← ez]
    exact S.sub_mem (h.stable hx) hx
  have nz : Int.cast (R := ℂ) ∘ z ≠ 0 := by
    intro hzero
    rw [hzero, smul_zero] at ez
    exact ne (sub_eq_zero.mp ez)
  have zm : M *ᵥ (Int.cast ∘ z) ≠ Int.cast ∘ z := by
    intro fix
    have p := h.pair hz hx
    rw [fix, ← sub_eq_zero, ← dotProduct_sub, ← mulVec_sub, ez,
      mulVec_smul, dotProduct_smul] at p
    exact smul_ne_zero nz3 (h.pos.dotProduct_mulVec_pos nz).ne' p
  have qm : q H (M *ᵥ (Int.cast ∘ x)) = q H (Int.cast ∘ x) :=
    congrArg Complex.re (h.pair hx hx)
  have qs := q_sub_le h.pos (M *ᵥ (Int.cast ∘ x)) (Int.cast ∘ x)
  rw [qm, ez, ← Complex.ofReal_ofNat, q_smul] at qs
  linarith only [qs, q_pos h.pos nz, min z ⟨hz, zm⟩]

theorem fixes_rat (h : StableIsometry S H U) (h3 : U.map (Int.castRingHom (ZMod 3)) = 1)
    (x : n → ℚ) (hx : Rat.cast ∘ x ∈ S) :
    U.map (Int.castRingHom ℂ) *ᵥ (Rat.cast ∘ x) = Rat.cast ∘ x := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose y hy using hb
  have ey : (b.val : ℂ) • (Rat.cast (K := ℂ) ∘ x) = Int.cast ∘ y := by
    funext i
    have := congrArg (Rat.cast (K := ℂ)) (hy i)
    simpa [zsmul_eq_mul] using this.symm
  apply smul_right_injective _ (show (b.val : ℂ) ≠ 0 by exact_mod_cast nonZeroDivisors.ne_zero b.property)
  beta_reduce
  rw [← mulVec_smul, ey]
  exact h.fixes_int h3 _ (ey ▸ S.smul_mem _ hx)

theorem fixes_conjugates {E : Type*} [Field E] [NumberField E]
    (h : StableIsometry S H U) (h3 : U.map (Int.castRingHom (ZMod 3)) = 1)
    (x : n → E) (hx : ∀ σ : E →+* ℂ, σ ∘ x ∈ S) (σ : E →+* ℂ) :
    U.map (Int.castRingHom ℂ) *ᵥ (σ ∘ x) = σ ∘ x := by
  let p : Matrix n Unit ℂ →ₗ[ℂ] (n → ℂ) :=
    { toFun := fun B => B.col (), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let M := U.map (Int.castRingHom ℂ)
  have : Exponential.CMType.rationalSpan (S.comap p) ≤
      ((LinearMap.eqLocus M.mulVecLin LinearMap.id).comap p).restrictScalars qbar :=
    Submodule.span_le.mpr (by
      rintro _ ⟨hv, v, rfl⟩
      exact h.fixes_rat h3 (v.col ()) hv)
  exact this (Exponential.CMType.descend (Matrix.of fun i (_ : Unit) => x i) (fun σ => hx σ) σ)

end StableIsometry

/-! ## Monodromy of polarized deformations -/

/-- The subspace of tensors on which the tensor powers of all the complex
structures agree. -/
def quarterSpace (d : ℕ) (F : Set (Matrix n n ℂ)) :
    Submodule ℂ ((Fin d → n) → ℂ) where
  carrier := {v | ∀ I ∈ F, ∀ J ∈ F, tp d I *ᵥ v = tp d J *ᵥ v}
  zero_mem' _ _ _ _ := by rw [mulVec_zero, mulVec_zero]
  add_mem' hv hw I hI J hJ := by
    rw [mulVec_add, mulVec_add, hv I hI J hJ, hw I hI J hJ]
  smul_mem' _ _ hv I hI J hJ := by rw [mulVec_smul, mulVec_smul, hv I hI J hJ]

variable {F : Set (Matrix n n ℂ)} {d : ℕ}

omit [DecidableEq n] in
private lemma quarter_comm {M : Matrix n n ℂ}
    (h : ∀ I ∈ F, ∃ J ∈ F, I * M = M * J)
    {v} (hv : v ∈ quarterSpace d F) {I K} (hI : I ∈ F) (hK : K ∈ F) :
    tp d I *ᵥ tp d M *ᵥ v = tp d M *ᵥ tp d K *ᵥ v := by
  obtain ⟨J, hJ, hj⟩ := h I hI
  rw [mulVec_mulVec, ← tp_mul, hj, tp_mul, ← mulVec_mulVec, hv J hJ K hK]

/-- Level-three monodromy fixes arithmetic tensors whose every conjugate
has constant quarter-turn over the family F. -/
theorem fixes_of_quarter {U : Matrix n n ℤ} (h3 : U.map (Int.castRingHom (ZMod 3)) = 1)
    (M : Matrix n n ℂ) (hM : U.map (Int.castRingHom ℂ) = M)
    (mon : ∀ I ∈ F, ∃ J ∈ F, I * M = M * J)
    (P J : Matrix n n ℂ) (hP : Mᵀ * P * M = P) (hJ : J ∈ F) (pos : (P * J).PosDef)
    {E : Type*} [Field E] [NumberField E] (x : (Fin d → n) → E)
    (hq : ∀ σ : E →+* ℂ, σ ∘ x ∈ quarterSpace d F) (σ : E →+* ℂ) :
    tp d M *ᵥ (σ ∘ x) = σ ∘ x := by
  have mc : Mᴴ = Mᵀ := by ext; simp [← hM]
  have mu : (tp d U).map (Int.castRingHom ℂ) = tp d M := by rw [← tp_map, hM]
  have st : StableIsometry (quarterSpace d F) (tp d (P * J)) (tp d U) := by
    refine ⟨?_, tp_posDef d pos, ?_⟩
    · intro v hv I hi I' hi'
      rw [mu, quarter_comm mon hv hi hJ, quarter_comm mon hv hi' hJ]
    · intro v w _ hw
      rw [mu, tp_mul, ← mulVec_mulVec, quarter_comm mon hw hJ hJ,
        star_mulVec, ← tp_conjTranspose, mc, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec, ← tp_mul, ← tp_mul, hP, mulVec_mulVec]
  rw [← mu]
  exact st.fixes_conjugates (by rw [← tp_map, h3, tp_one]) x hq σ

lemma quarter_mem {v : (Fin d → n) → ℂ} {w : ℂ}
    (h : ∀ J ∈ F, J * J = -1) (hv : ∀ J ∈ F, dtp d J *ᵥ v = w • v) :
    v ∈ quarterSpace d F := by
  intro I hi J hj
  rw [tp_quarter_eigen (h I hi) (hv I hi), tp_quarter_eigen (h J hj) (hv J hj)]

end OAI.NumberTheory.Transcendence.MixedTate.Andre
