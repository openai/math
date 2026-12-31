module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixBase

/-!
# Independent columns and bridge
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

variable {M} {e : τ → ι} [Fintype ι] {p : M.Rect ι κ} {ρ σ : Type}

namespace Independent

lemma anchors [Fintype ρ] (h : M.Independent e p)
    {i : ι → ρ} (hi : Function.Injective i) :
    M.Independent (i ∘ e) (M.entry i * p) := by
  obtain ⟨R, hR, hRe⟩ := h
  refine ⟨R * (M.entry i)ᴴ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.entry i)ᴴ, M.entry_isometry hi,
      M.eye_mul, hR]
  · rw [← M.entry_mul_entry, Matrix.mul_assoc, ← Matrix.mul_assoc (M.entry i)ᴴ,
      M.entry_isometry hi, M.eye_mul, hRe]

lemma display [Fintype τ] (h : M.Independent e p) (j : ρ → τ) :
    M.Independent (e ∘ j) p := by
  obtain ⟨R, hR, hRe⟩ := h
  exact ⟨R, hR, by rw [← M.entry_mul_entry, ← Matrix.mul_assoc, hRe, Matrix.zero_mul]⟩

lemma columns [Fintype κ] (h : M.Independent e p) {i : ρ → κ} (hi : Function.Injective i) :
    M.Independent e (p * M.entry i) := by
  obtain ⟨R, hR, hRe⟩ := h
  refine ⟨(M.entry i)ᴴ * R, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, hR, M.eye_mul, M.entry_isometry hi]
  · rw [Matrix.mul_assoc, hRe, Matrix.mul_zero]

lemma left [Fintype κ] [Fintype σ] {q : M.Rect ι σ}
    (h : M.Independent e (fromCols p q)) : M.Independent e p := by
  have t := h.columns Sum.inl_injective
  rw [M.mul_entry] at t
  exact t

lemma right [Fintype κ] [Fintype σ] {q : M.Rect ι σ}
    (h : M.Independent e (fromCols p q)) : M.Independent e q := by
  have t := h.columns Sum.inr_injective
  rw [M.mul_entry] at t
  exact t

/-- To extend an independent list it suffices to exhibit a left test
on the new columns killing the display and the old columns. -/
lemma extend (h : M.Independent e p)
    {q : M.Rect ι σ} [Fintype σ]
    (S : M.Rect σ ι) (hq : S * q = M.eye _) (hp : S * p = 0)
    (he : S * M.entry e = 0) :
    M.Independent e (fromCols p q) := by
  obtain ⟨R, hR, hRe⟩ := h
  refine ⟨fromRows (R - (R*q)*S) S, ?_, ?_⟩
  · rw [fromRows_mul_fromCols, Matrix.sub_mul, Matrix.sub_mul]
    rw [Matrix.mul_assoc (R*q), Matrix.mul_assoc (R*q) S q, hp, hq, M.mul_eye,
      Matrix.mul_zero, sub_zero, hR, sub_self]
    exact (M.eye_attach.trans (M.attach_zero_block _ _)).symm
  · rw [fromRows_mul, Matrix.sub_mul, Matrix.mul_assoc (R*q), he, hRe,
      Matrix.mul_zero, sub_self, fromRows_zero]

lemma fresh [Fintype σ] (h : M.Independent e p)
    (q : M.Rect ι σ) {F : M.Sq σ} (hF : M.inv F * F = M.eye _) :
    M.Independent (Sum.inl ∘ e) (fromCols (M.entry Sum.inl * p) (fromRows q F)) := by
  classical
  apply (h.anchors Sum.inl_injective).extend (fromCols 0 (M.inv F))
  · rw [fromCols_mul_fromRows, Matrix.zero_mul, zero_add, hF]
  · rw [← Matrix.mul_assoc, M.entry_inl, fromCols_mul_fromRows]
    simp
  · rw [← M.entry_mul_entry, ← Matrix.mul_assoc, M.entry_inl, fromCols_mul_fromRows]
    simp

/-- Join lists on two sets of anchors that overlap only on display. -/
lemma amalgamate {υ : Type} [Fintype υ] [Fintype ρ] [Fintype σ]
    (hp : M.Independent e p) {e' : τ → ρ} {q : M.Rect ρ σ} (hq : M.Independent e' q)
    {i : ι → υ} {j : ρ → υ} (hi : Function.Injective i) (hj : Function.Injective j)
    (hover : ∀ a b, i a = j b → ∃ d, e' d = b) :
    M.Independent (i ∘ e) (fromCols (M.entry i * p) (M.entry j * q)) := by
  classical
  obtain ⟨S, hS, hSe⟩ := hq
  have cross : S * (M.entry j)ᴴ * M.entry i = 0 := by
    rw [M.mul_entry]
    rw [M.mul_entry] at hSe
    ext a b : 1
    rw [submatrix_apply, mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases h : i b = j c
    · obtain ⟨d, rfl⟩ := hover b c h
      have hd : S a (e' d) = 0 :=
        congrArg (fun F : M.Rect σ τ => F a d) hSe
      simp [hd]
    · simp [h]
  apply (hp.anchors hi).extend (S * (M.entry j)ᴴ)
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.entry j)ᴴ, M.entry_isometry hj,
      M.eye_mul, hS]
  · rw [← Matrix.mul_assoc, cross, Matrix.zero_mul]
  · rw [← M.entry_mul_entry, ← Matrix.mul_assoc, cross, Matrix.zero_mul]

lemma prescribe [Fintype τ] [Fintype κ] (h : M.Independent e p)
    (he : Function.Injective e) (D : M.Rect τ σ) (C : M.Rect κ σ) :
    ∃ F : M.Rect ι σ, (M.entry e)ᴴ * F = D ∧ pᴴ * F = C := by
  obtain ⟨R, hR, hRe⟩ := h
  refine ⟨M.entry e * D + Rᴴ * (C - pᴴ * (M.entry e * D)), ?_, ?_⟩
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, M.entry_isometry he, M.eye_mul,
      ← Matrix.mul_assoc, ← conjTranspose_mul, hRe, conjTranspose_zero,
      Matrix.zero_mul, add_zero]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc pᴴ Rᴴ, ← conjTranspose_mul, hR,
      conjTranspose_eye, M.eye_mul]
    abel

lemma empty [IsEmpty κ] : M.Independent e p :=
  ⟨0, Subsingleton.elim .., Subsingleton.elim ..⟩

end Independent
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

/-!
## The hidden bridge
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg

open Matrix
open scoped Analysis.Langlands.Frobenius BlockNorm

variable (M : ModeAlg) {ι κ τ : Type}

/-- Independent hidden columns realizing a displayed covariance. -/
structure Realizes [Fintype ι] [Fintype κ]
    (e : τ → ι) (q : M.Rect ι κ) (X : M.Sq τ) : Prop where
  base : M.BasePD q
  independent : M.Independent e q
  display : (M.fullCov q).submatrix e e = X

variable {M} [Fintype ι] [Fintype τ] [Fintype κ]
variable {e : τ → ι} {q : M.Rect ι κ} {K X Y : M.Sq τ}

omit [Fintype τ] in
lemma BasePD.display_ge (h : M.BasePD q) (he : Function.Injective e) :
    M.PSD ((M.fullCov q).submatrix e e - M.eye _) := by
  rw [← M.eye_submatrix he]
  exact h.ge_eye.submatrix e

omit [Fintype τ] in
lemma BasePD.display_eq (h : M.BasePD q) (he : Function.Injective e) :
    (M.fullCov q).submatrix e e = M.eye _ +
      ((M.entry e)ᴴ * q) * M.inv (M.resp (M.eye _) q) * ((M.entry e)ᴴ * q)ᴴ := by
  rw [← M.sandwich_entryH, h.fullCov_eq, map_add, sandwich_apply, M.mul_eye,
    conjTranspose_conjTranspose, M.entry_isometry he]
  simp [sandwich_apply, Matrix.mul_assoc]

private structure Seed (e : τ → ι) (K : M.Sq τ) (b F : M.Rect ι τ) : Prop where
  inj : Function.Injective e
  pd : M.PD K
  base : M.BasePD b
  display : (M.entry e)ᴴ * F = K
  cov : M.fullCov b = M.eye _ + F * M.inv K * Fᴴ

namespace Seed
variable {b F : M.Rect ι τ}

private lemma display_all (h : Seed e K b F) :
    (M.entry e)ᴴ * M.fullCov b = (M.entry e)ᴴ + Fᴴ := by
  rw [h.cov, Matrix.mul_add, M.mul_eye, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    h.display, h.pd.mul_inv_eye, M.eye_mul]

private lemma display_cov (h : Seed e K b F) :
    (M.fullCov b).submatrix e e = M.eye _ + K := by
  rw [← M.sandwich_entryH, sandwich_apply, h.display_all, conjTranspose_conjTranspose,
    Matrix.add_mul, M.entry_isometry h.inj]
  have t := congrArg Matrix.conjTranspose h.display
  simpa [h.pd.hermitian.eq] using t

private lemma joint (h : Seed e K b F)
    (hc : Fᴴ * q = -((M.entry e)ᴴ * q))
    (hq : M.BasePD q)
    (hx : M.PD (M.eye _ + K - (M.fullCov q).submatrix e e)) :
    M.BasePD (fromCols q b) ∧
      (M.fullCov (fromCols q b)).submatrix e e = M.eye _ + K := by
  -- The common display can't see the next installation.
  have invisible : (M.entry e)ᴴ * (M.fullCov b * q) = 0 := by
    rw [← Matrix.mul_assoc, h.display_all, Matrix.add_mul, hc, add_neg_cancel]
  have ha : M.PD (M.attach K ((M.entry e)ᴴ * q) (M.resp (M.eye _) q)) := by
    rw [M.pd_attach_iff hq.resp, schur]
    rwa [hq.display_eq h.inj, add_sub_add_left_eq_sub] at hx
  have step : M.PD (M.resp (M.fullCov b) q) := by
    have hh : qᴴ * F = - ((M.entry e)ᴴ * q)ᴴ := by
      simpa using congrArg Matrix.conjTranspose hc
    rw [resp, h.cov, Matrix.mul_add, Matrix.add_mul, ← sub_sub]
    change M.PD (M.resp (M.eye _) q - _)
    rw [← Matrix.mul_assoc qᴴ, ← Matrix.mul_assoc qᴴ, hh, Matrix.mul_assoc _ Fᴴ, hc]
    simpa [schur] using ha.swap.schur
  have both := M.basePD_fromCols.mpr ⟨h.base, step⟩
  refine ⟨M.basePD_swap.mp both, ?_⟩
  rw [M.fullCov_swap, both.fullCov_fromCols, install_eq_sandwich,
    ← M.sandwich_entryH, map_add, M.sandwich_entryH, h.display_cov,
    M.sandwich_sandwich, invisible]
  simp [sandwich_apply]

private lemma of_scaled (he : Function.Injective e) (hk : M.PD K)
    {t : ℝ} (ht : 0 < t)
    (hb : M.resp (M.eye _) b = (t*t) • K)
    (hd : (M.entry e)ᴴ * b = t • K) :
    Seed e K b (t⁻¹ • b) := by
  have h : M.BasePD b := by
    rw [M.basePD_iff_resp, hb]
    exact hk.smul (mul_pos ht ht)
  refine ⟨he, hk, h, ?_, ?_⟩
  · rw [Matrix.mul_smul, hd, inv_smul_smul₀ ht.ne']
  · rw [h.fullCov_eq, hb, hk.inv_smul (mul_pos ht ht).ne']
    simp [smul_smul]

end Seed

open Filter Topology

private lemma grow (hk : M.PD K) (D : M.Rect ι τ) :
    ∃ t : ℝ, 0 < t ∧ ∃ G : M.Sq τ, M.inv G * G = M.eye _ ∧
      M.resp (M.eye _) (fromRows (t • D) G) = (t*t) • K := by
  have lim : Tendsto (fun t : ℝ => M.eye τ - (t*t) • (K + Dᴴ*D))
      (𝓝[>] 0) (𝓝 (M.eye τ)) := by
    have ht : Continuous (fun t : ℝ => M.eye τ - (t*t) • (K + Dᴴ*D)) := by fun_prop
    simpa [ContinuousWithinAt] using ht.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  obtain ⟨t, ht, h⟩ := (eventually_mem_nhdsWithin.and (lim.eventually M.pd_eye.near)).exists
  specialize h (M.hermitian_eye.sub
    ((hk.hermitian.add (M.psd_gram' D).hermitian).smul (by rfl)))
  classical
  obtain ⟨G, u, eq⟩ := h.gram'
  refine ⟨t, ht, G, by rw [M.inv_mul u, M.eye_eq], ?_⟩
  rw [resp, M.mul_eye, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows, ← eq]
  simp [smul_smul]
  abel

private lemma create (he : Function.Injective e) (hk : M.PD K)
    (hi : M.Independent e q) :
    ∃ b F : M.Rect (ι ⊕ τ) τ, Seed (Sum.inl ∘ e) K b F ∧
      M.Independent (Sum.inl ∘ e) (fromCols (M.entry Sum.inl * q) b) ∧
      Fᴴ * (M.entry Sum.inl * q) = -((M.entry e)ᴴ * q) := by
  classical
  obtain ⟨D, hD, hq⟩ := hi.prescribe he K (-(qᴴ * M.entry e))
  obtain ⟨t, ht, G, hG, h⟩ := grow hk D
  refine ⟨_, _, Seed.of_scaled (Sum.inl_injective.comp he) hk ht h ?_,
    hi.fresh _ hG, ?_⟩
  · rw [← M.entry_mul_entry, conjTranspose_mul, Matrix.mul_assoc, M.entry_inl,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp [hD]
  · have hh : Dᴴ * q = -((M.entry e)ᴴ * q) := by
      simpa using congrArg Matrix.conjTranspose hq
    rw [← Matrix.mul_assoc, conjTranspose_smul, Matrix.smul_mul,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, M.entry_inl,
      fromCols_mul_fromRows]
    simp [ht.ne', hh]

variable {ρ : Type} [Fintype ρ]

omit [Fintype ρ] in
private lemma Independent.select (j : ρ → κ) (hj : Function.Injective j)
    {c : M.Rect ι τ} (hi : M.Independent e (fromCols q c)) :
    M.Independent e (fromCols (q * M.entry j) c) := by
  have hij : Function.Injective (Sum.map j (@id τ)) := by
    rintro (a|a) (b|b) <;> simp [hj.eq_iff]
  have h := hi.columns hij
  rw [M.mul_entry] at h
  rw [M.mul_entry]
  convert h using 1
  ext i (k|k) : 1 <;> rfl

omit [Fintype τ] in
lemma Realizes.anchors (h : M.Realizes e q X) {i : ι → ρ} (hi : Function.Injective i) :
    M.Realizes (i ∘ e) (M.entry i * q) X :=
  ⟨h.base.isometry (M.entry_isometry hi), h.independent.anchors hi, by
    rw [← submatrix_submatrix, h.base.fullCov_entry hi, h.display]⟩

/-- One new realization bridges all sublists under the common strict upper bound.
The initial list need only be independent, not base-positive. -/
lemma Independent.bridge (hi : M.Independent e q) (he : Function.Injective e)
    (hy : M.PD (Y - M.eye _)) :
    ∃ b : M.Rect (ι ⊕ τ) τ,
      M.Realizes (Sum.inl ∘ e) b Y ∧
      ∀ {α : Type} [Fintype α] (j : α → κ), Function.Injective j →
        ∀ p, q.submatrix id j = p →
          M.BasePD p → M.PD (Y - (M.fullCov p).submatrix e e) →
          M.Realizes (Sum.inl ∘ e) (fromCols (M.entry Sum.inl * p) b) Y := by
  obtain ⟨b, F, h, hi', hc⟩ := create he hy hi
  have add : M.eye τ + (Y - M.eye τ) = Y := by abel
  refine ⟨b, ⟨h.base, hi'.right, h.display_cov.trans add⟩, ?_⟩
  intro α _ j hj p hp hq hx
  rw [← M.mul_entry] at hp
  subst p
  let i : ι → ι ⊕ τ := Sum.inl
  have ii : Function.Injective i := Sum.inl_injective
  have hc' : Fᴴ * (M.entry i * (q * M.entry j)) =
      -((M.entry (i ∘ e))ᴴ * (M.entry i * (q * M.entry j))) := by
    rw [← M.entry_mul_entry i, conjTranspose_mul, Matrix.mul_assoc (M.entry e)ᴴ,
      ← Matrix.mul_assoc (M.entry i)ᴴ, M.entry_isometry ii, M.eye_mul,
      ← Matrix.mul_assoc (M.entry i), ← Matrix.mul_assoc, hc]
    simp [Matrix.mul_assoc]
  obtain ⟨hbase, hdisp⟩ := h.joint hc' (hq.isometry (M.entry_isometry ii)) (by
    rw [add, ← submatrix_submatrix, hq.fullCov_entry ii]; exact hx)
  exact ⟨hbase, by rw [← Matrix.mul_assoc]; exact hi'.select _ hj, hdisp.trans add⟩

lemma exists_bridge (he : Function.Injective e) {q' : M.Rect ι ρ}
    (hi : M.Independent e (fromCols q q'))
    (hq : M.BasePD q) (hq' : M.BasePD q')
    (hx : M.PD (Y - (M.fullCov q).submatrix e e))
    (hx' : M.PD (Y - (M.fullCov q').submatrix e e)) :
    ∃ b : M.Rect (ι ⊕ τ) τ,
      M.Realizes (Sum.inl ∘ e) b Y ∧
      M.Realizes (Sum.inl ∘ e) (fromCols (M.entry Sum.inl * q) b) Y ∧
      M.Realizes (Sum.inl ∘ e) (fromCols (M.entry Sum.inl * q') b) Y := by
  have hy : M.PD (Y - M.eye _) := by simpa using hx.add (hq.display_ge he)
  obtain ⟨b, hb, h⟩ := hi.bridge he hy
  exact ⟨b, hb, h _ Sum.inl_injective q rfl hq hx, h _ Sum.inr_injective q' rfl hq' hx'⟩

lemma exists_realization (hy : M.PD (Y - M.eye _)) :
    ∃ q : M.Rect (τ ⊕ τ) τ, M.Realizes Sum.inl q Y := by
  have hi : M.Independent id (0 : M.Rect τ Empty) := Independent.empty
  obtain ⟨q, hq, -⟩ := hi.bridge Function.injective_id hy
  exact ⟨q, hq⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg
