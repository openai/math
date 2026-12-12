module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.BinomialMoments

/-!
# Return groups and changes of marking

A change of marking intertwines the finite-register corrections by permuting
the sheets and rescaling windings. The return group is normalized and only
finitely many moments are needed, with a bound uniform in the register size.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape

open Matrix

variable (s : Shape) {A B : Type*} [CommRing A] [CommRing B]
variable (c : s.Code) (i : s.Q)

section generators

variable (a : s.Q →₀ ℕ) (b : A)

@[simp] lemma residue_zero : s.residue c a b 0 = 1 := by simp [residue]

lemma residue_add (e f) :
    s.residue c a b (e+f) = s.residue c a b e * s.residue c a b f := by
  unfold residue; rw [add_smul, shear_add]

lemma residue_neg (e) : s.residue c a b (-e) = (s.residue c a b e)⁻¹ := by
  unfold residue; rw [neg_smul, shear_neg]

lemma trans_mul_residue (v) (e) :
    s.trans v * s.residue c a b e = s.residue c a (b + dot a v) e * s.trans v := by
  unfold residue
  rw [((s.low_res c a b).smul e).trans_mul_shear, map_smul, shift_res]
  simp [dot_sum]

lemma scale_mul_residue (χ : Aˣ) (e) :
    s.scale χ * s.residue c a b e =
      s.residue c a ((χ:A)*b) ((χ:A)*e) * s.scale χ := by
  rw [residue, residue, ((s.scales_res (χ : A) c a b).smul e).shear,
    mul_comm _ e, mul_smul]

end generators

section twist

variable (χ ψ : Aˣ) (v w : s.Q → A)

lemma trans_commute : Commute (s.trans v) (s.trans w) := by
  show s.trans v * s.trans w = _
  rw [← trans_add, ← trans_add, add_comm]

lemma twist_mul_trans :
    s.twist χ v * s.trans w =
      s.trans ((↑χ⁻¹ : A) • w) * s.twist χ v := by
  rw [twist, mul_assoc, (s.trans_commute _ _).eq,
    ← mul_assoc, scale_mul_trans, mul_assoc]

lemma trans_mul_scale :
    s.trans v * s.scale χ = s.scale χ * s.trans ((↑χ⁻¹ : A) • v) := by
  rw [scale_mul_trans, smul_smul, Units.mul_inv, one_smul]

@[simp] lemma twist_one : s.twist 1 v = s.trans v := by simp [twist]

@[simp] lemma twist_zero : s.twist χ 0 = s.scale χ⁻¹ := by simp [twist]

/-- Successive marking changes, first ψ,w then χ,v.
Total shift in old units = w + ψv. -/
lemma twist_mul_twist :
    s.twist χ v * s.twist ψ w = s.twist (ψ * χ) (w + (ψ : A) • v) := by
  rw [twist, twist, twist, mul_assoc, ← mul_assoc (s.trans _), trans_mul_scale, inv_inv,
    mul_assoc, ← mul_assoc, ← scale_mul, ← trans_add, _root_.mul_inv_rev, add_comm]

lemma inv_twist :
    (s.twist χ v)⁻¹ = s.twist χ⁻¹ (-((↑χ⁻¹ : A) • v)) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [twist_mul_twist, inv_mul_cancel, neg_add_cancel, twist_one, trans_zero]

/-- Relabel sheets, forward direction: from new to old labeling. -/
def relabel : Equiv.Perm (s.Sheet c i A) where
  toFun p := (p.1, (χ : A) * p.2 - dot p.1 v)
  invFun p := (p.1, (↑χ⁻¹ : A) * (p.2 + dot p.1 v))
  left_inv _ := by simp
  right_inv _ := by simp

lemma relabel_apply (p) :
    s.relabel c i χ v p = (p.1, (χ : A) * p.2 - dot p.1 v) := rfl

lemma relabel_symm_apply (p) :
    (s.relabel c i χ v).symm p = (p.1, (↑χ⁻¹ : A) * (p.2 + dot p.1 v)) := rfl

lemma relabel_relabel (p) :
    s.relabel c i ψ w (s.relabel c i χ v p) =
      s.relabel c i (ψ * χ) (w + (ψ : A) • v) p := by
  simp [relabel_apply, dot_add, dot_smul]
  ring

lemma relabel_one_zero (p : s.Sheet c i A) : s.relabel c i 1 0 p = p := by
  simp [relabel_apply]

lemma relabel_symm :
    (s.relabel c i χ v).symm = s.relabel c i χ⁻¹ (-((↑χ⁻¹ : A) • v)) := by
  refine Equiv.ext fun p => ?_
  apply (s.relabel c i χ v).injective
  simp [relabel_relabel, smul_smul, relabel_one_zero]

end twist

section finite

variable [Fintype A] (χ : Aˣ) (v : s.Q → A)
variable (δ : s.Sheet c i A → A)

lemma low_headwind : s.Low (s.headwind c i δ) :=
  Low.sum fun p _ => (s.low_res c p.1 p.2).smul _

lemma G_single [DecidableEq A] (p) (e : A) :
    s.G c i (Pi.single p e) = s.residue c p.1 p.2 e := by
  simp [G, headwind, Pi.single_apply, ite_smul, residue]

lemma twist_mul_G :
    s.twist χ v * s.G c i δ =
      s.G c i ((↑χ⁻¹ : A) • (δ ∘ s.relabel c i χ v)) * s.twist χ v := by
  rw [twist, G, G, mul_assoc, (s.low_headwind c i δ).trans_mul_shear, ← mul_assoc, ← mul_assoc]
  congr 1
  apply Scales.shear
  rw [headwind, map_sum, headwind]
  conv_rhs => rw [← Equiv.sum_comp (s.relabel c i χ v).symm]
  refine Scales.sum fun p _ => ?_
  rw [map_smul, shift_res, show dot (p.1 : s.Q →₀ ℕ) (-v) = -dot p.1 v by simp [dot_sum],
    sub_neg_eq_add, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply,
    relabel_symm_apply, smul_eq_mul, mul_comm _ (δ p), mul_smul]
  exact (s.scales_res _ _ _ _).smul _

lemma trans_mul_G :
    s.trans v * s.G c i δ = s.G c i (δ ∘ s.relabel c i 1 v) * s.trans v := by
  simpa using s.twist_mul_G c i 1 v δ

lemma scale_mul_G :
    s.scale χ * s.G c i δ =
      s.G c i ((χ : A) • (δ ∘ s.relabel c i χ⁻¹ 0)) * s.scale χ := by
  simpa using s.twist_mul_G c i χ⁻¹ 0 δ

lemma G_eq_one_of_moments
    (h : ∀ a k, k < s.R → ∑ b, δ (a,b) * b^k = 0) :
    s.G c i δ = 1 := by
  suffices he : s.headwind c i δ = 0 by rw [G, he, shear_zero]
  rw [headwind, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [res_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  have he : ∑ b, δ (a,b) * (-b)^k = 0 := by
    calc
      _ = (∑ b, δ (a,b) * b^k) * (-1)^k := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, ← mul_pow, mul_neg_one]
      _ = 0 := by rw [h _ _ (Finset.mem_range.mp hk), zero_mul]
  rw [← Finset.sum_smul, he, zero_smul]

lemma G_eq_of_moments (δ' : s.Sheet c i A → A)
    (h : ∀ a k, k < s.R → ∑ b, δ (a,b) * b^k = ∑ b, δ' (a,b) * b^k) :
    s.G c i δ = s.G c i δ' := by
  rw [← mul_inv_eq_one, ← G_neg, ← G_add]
  apply G_eq_one_of_moments
  intro a k hk
  simp [add_mul, Finset.sum_add_distrib, h a k hk]

lemma residue_mem_returns (a : s.active c i) (b e : A) :
    s.residue c a b e ∈ s.returns c i A := by
  classical
  rw [← s.G_single c i (a,b) e]
  exact s.G_mem_returns c i _

end finite

section group

variable [Fintype A]

lemma mem_returns {g : GL s.Wire A} :
    g ∈ s.returns c i A ↔ ∃ d δ, g = s.G c i δ * s.trans (Pi.single i d) := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      rcases h with ⟨d,rfl⟩|⟨δ,rfl⟩
      · exact ⟨d,0,by simp⟩
      · exact ⟨0,δ,by simp⟩
    | one => exact ⟨0,0,by simp⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨d,δ,rfl⟩ := ih₁
      obtain ⟨d',δ',rfl⟩ := ih₂
      rw [mul_assoc, ← mul_assoc (s.trans _), trans_mul_G, mul_assoc _ (s.trans _),
        ← trans_add, ← Pi.single_add, ← mul_assoc, ← G_add]
      exact ⟨_,_,rfl⟩
    | inv _ _ ih =>
      obtain ⟨d,δ,rfl⟩ := ih
      rw [_root_.mul_inv_rev, ← trans_neg, ← G_neg, trans_mul_G, ← Pi.single_neg]
      exact ⟨_,_,rfl⟩
  · rintro ⟨d,δ,rfl⟩
    exact (s.returns c i A).mul_mem (s.G_mem_returns c i _) (s.trans_mem_returns c i _)

lemma twist_conj_mem_returns (χ : Aˣ) (v) {g} (hg : g ∈ s.returns c i A) :
    s.twist χ v * g * (s.twist χ v)⁻¹ ∈ s.returns c i A := by
  rw [mem_returns] at hg ⊢
  obtain ⟨d,δ,rfl⟩ := hg
  rw [← mul_assoc (s.twist _ _), twist_mul_G, mul_assoc _ (s.twist _ _),
    twist_mul_trans, ← mul_assoc _ (s.trans _) (s.twist _ _), mul_inv_cancel_right,
    ← Pi.single_smul]
  exact ⟨_,_,rfl⟩

lemma twist_mem_normalizer (χ : Aˣ) (v) :
    s.twist χ v ∈ Subgroup.normalizer (s.returns c i A) := by
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨s.twist_conj_mem_returns c i χ v, fun h => ?_⟩
  have : (s.twist χ v)⁻¹ * (s.twist χ v * g * (s.twist χ v)⁻¹) * ((s.twist χ v)⁻¹)⁻¹
      ∈ s.returns c i A := by
    rw [inv_twist] at h ⊢
    exact s.twist_conj_mem_returns c i _ _ h
  simpa [mul_assoc] using this

lemma trans_mem_normalizer (v : s.Q → A) :
    s.trans v ∈ Subgroup.normalizer (s.returns c i A) := by
  simpa using s.twist_mem_normalizer c i 1 v

lemma scale_mem_normalizer (χ : Aˣ) :
    s.scale χ ∈ Subgroup.normalizer (s.returns c i A) := by
  simpa using s.twist_mem_normalizer c i χ⁻¹ 0

lemma G_eq_one_of_empty (he : s.active c i = ∅) (δ : s.Sheet c i A → A) :
    s.G c i δ = 1 := by
  have hz : δ = 0 := by
    funext p
    exact ((Finset.Nonempty.ne_empty ⟨_,p.1.prop⟩) he).elim
  rw [hz, G_zero]

@[simp] lemma G_code_zero (δ : s.Sheet 0 i A → A) : s.G 0 i δ = 1 :=
  s.G_eq_one_of_empty 0 i (s.active_zero i) _

lemma mem_returns_zero {g : GL s.Wire A} :
    g ∈ s.returns 0 i A ↔ ∃ d, g = s.trans (Pi.single i d) := by
  simp [mem_returns]

lemma G_mem_of_residue {K : Subgroup (GL s.Wire A)}
    (h : ∀ a ∈ s.active c i, ∀ b e, s.residue c a b e ∈ K) (δ) :
    s.G c i δ ∈ K := by
  exact Finset.sum_induction _ (fun x => s.shear x ∈ K)
    (fun x y hx hy => by rw [shear_add]; exact K.mul_mem hx hy)
    (by rw [shear_zero]; exact K.one_mem)
    (fun p _ => h p.1 p.1.prop p.2 (δ p))

lemma returns_le_of_residue {K : Subgroup (GL s.Wire A)}
    (ht : ∀ d, s.trans (Pi.single i d) ∈ K)
    (hr : ∀ a ∈ s.active c i, ∀ b e, s.residue c a b e ∈ K) : s.returns c i A ≤ K :=
  s.returns_le c i ht (s.G_mem_of_residue c i hr)

lemma map_mem_returns [Fintype B] (φ : A →+* B) {g} (hg : g ∈ s.returns c i A) :
    GeneralLinearGroup.map φ g ∈ s.returns c i B := by
  suffices s.returns c i A ≤ (s.returns c i B).comap (GeneralLinearGroup.map φ) from this hg
  apply returns_le_of_residue
  · intro d
    rw [Subgroup.mem_comap, map_trans,
      show φ ∘ Pi.single i d = Pi.single i (φ d) by
        funext j; simp [Pi.single_apply, apply_ite φ]]
    exact s.trans_mem_returns c i _
  · intro a ha b e
    rw [Subgroup.mem_comap, map_residue]
    exact s.residue_mem_returns c i ⟨a,ha⟩ _ _

end group

end OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape
