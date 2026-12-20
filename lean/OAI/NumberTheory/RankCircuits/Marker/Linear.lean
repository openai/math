module
public import OAI.NumberTheory.RankCircuits.Marker.Magnitude

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Matrix

variable {I : Obj} [HIdx I]

open Classical in
theorem hm_one_apply (i j : I) :
    hm (1 : HGL I ℝ) i j = if i=j then 1 else 0 := by
  standardize; by_cases h : i=j <;> simp [h]

omit [HIdx I] in
@[simp] theorem htrans_htrans_sq (A : HMatrix I I ℝ) : htrans (htrans A) = A := by
  standardize; rfl

theorem htrans_mul_sq (A B : HMatrix I I ℝ) :
    htrans (A*B) = htrans B * htrans A := by standardize; exact transpose_mul ..

/-- Identity rows and columns off a given support. -/
@[internal] def FixedOff (p : IPred I) (g : HGL I ℝ) : Prop :=
  ∀ i j, (i ∉ p ∨ j ∉ p) → hm g i j = hm (1 : HGL I ℝ) i j

variable {g k : HGL I ℝ} {p : IPred I}

theorem fixedOff_one (p : IPred I) : FixedOff p 1 := fun _ _ _ => rfl

theorem FixedOff.mono (h : FixedOff p g) {q : IPred I} (le : ∀ i, i ∈ p → i ∈ q) :
    FixedOff q g := fun i j t => h i j (t.imp (mt (le i)) (mt (le j)))

theorem FixedOff.row (h : FixedOff p g) (k : HGL I ℝ) {i : I} (hi : i ∉ p) (j : I) :
    hm (g*k) i j = hm k i j := by
  standardize with hi h
  rw [Units.val_mul,mul_apply]
  simp [fun j => h i j (Or.inl hi),Matrix.one_apply]

theorem FixedOff.col (h : FixedOff p g) (k : HGL I ℝ) {j : I} (hj : j ∉ p) (i : I) :
    hm (k*g) i j = hm k i j := by
  standardize with hj h
  rw [Units.val_mul,mul_apply]
  simp [fun i => h i j (Or.inr hj),Matrix.one_apply]

theorem FixedOff.mul (h : FixedOff p g) (h' : FixedOff p k) :
    FixedOff p (g*k) := by
  rintro i j (hi | hj)
  · exact (h.row _ hi _).trans (h' _ _ (.inl hi))
  · exact (h'.col _ hj _).trans (h _ _ (.inr hj))

theorem FixedOff.inv (h : FixedOff p g) : FixedOff p (g⁻¹) := by
  rintro i j (hi | hj)
  · rw [← h.row _ hi,mul_inv_cancel]
  · rw [← h.col _ hj,inv_mul_cancel]

/-- Orthogonal matrix. -/
@[internal] def Turn (g : HGL I ℝ) : Prop := htrans (hm g) = hm g⁻¹

theorem turn_one : Turn (1 : HGL I ℝ) := by standardize; simp

theorem turn_iff : Turn g ↔ htrans (hm g) * hm g = 1 := by
  constructor
  · intro h
    rw [h,← hm_mul,inv_mul_cancel,hm_one]
  · intro h
    unfold Turn
    exact calc
      _ = htrans (hm g) * hm g * hm g⁻¹ := by
        rw [mul_assoc,← hm_mul,mul_inv_cancel,hm_one,mul_one]
      _ = _ := by rw [h,one_mul]

theorem Turn.mul (h : Turn g) (h' : Turn k) : Turn (g*k) := by
  unfold Turn
  rw [hm_mul,htrans_mul_sq,h,h',_root_.mul_inv_rev,hm_mul]

theorem Turn.inv (h : Turn g) : Turn g⁻¹ := by
  unfold Turn; rw [inv_inv, ← h,htrans_htrans_sq]

theorem Turn.det (h : Turn g) : |hdet (hm g)| = 1 := by
  rw [turn_iff] at h
  standardize with h
  have sq := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_one] at sq
  rw [← Real.sqrt_sq_eq_abs,pow_two,sq,Real.sqrt_one]

theorem Turn.dot (h : Turn g) (x y : I ⟶ᵢ ℝˢ) :
    hdot (hmvec (hm g) x) (hmvec (hm g) y) = hdot x y := by
  rw [turn_iff] at h
  standardize with h
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,h,one_mulVec]

theorem Turn.hvnorm (h : Turn g) (x : I ⟶ᵢ ℝˢ) :
    hvnorm (hmvec (hm g) x) = hvnorm x := by
  rw [← sq_eq_sq₀ (hvnorm_nonneg _) (hvnorm_nonneg _), hvnorm_sq, hvnorm_sq,h.dot]

theorem Turn.entry (h : Turn g) (i j : I) : |hm g i j| ≤ 1 := by
  let x := hsingle j (1 : ℝˢ)
  have : hmvec (hm g) x i = hm g i j := by unfold x; standardize; simp [mulVec]
  rw [← this]
  exact (entry_le_hvnorm ..).trans_eq (by unfold x; rw [h.hvnorm,hvnorm_hsingle,abs_one])

theorem Turn.mild (h : Turn g) {G : Scale} (hi : G.Mod (hcard I)) : Mild G g :=
  ⟨hfrob_mod hi hi (fun i j => by trop [h.entry i j]),
    hfrob_mod hi hi (fun i j => by trop [h.inv.entry i j])⟩

end OAI.NumberTheory.RankCircuits.NSA
