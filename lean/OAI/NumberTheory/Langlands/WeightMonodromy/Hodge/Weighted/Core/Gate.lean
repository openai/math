module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Receipt

/-!
# Gate matrices

Coordinates dual to the row frame (via the Gram pairing)
make *right translations* of rows appear as rows of the matrix of
*left translation*. We use finite ordinal indexing.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Matrix

namespace Core

variable {p : ℕ} [Fact p.Prime] (c : Core p)

abbrev Index := Fin (Fintype.card c.R.ι)

def idx : c.Index ≃ c.R.ι := (Fintype.equivFin _).symm

def bar (i : c.Index) := c.R.frame (c.idx i)

abbrev Mat := Matrix c.Index c.Index (integers c.K)

def castMat : c.Mat →+* Matrix c.Index c.Index c.K :=
  (integers c.K).subtype.mapMatrix

theorem castMat_inj : Function.Injective c.castMat := fun _ _ h =>
  Matrix.ext fun i j => Subtype.ext (congrArg (fun A => A i j) h)

def mark (g : AbsGal ℚ) (i : c.Index) : integers c.K :=
  ⟨c.R.row g (c.idx i), (pi_norm_le_iff_of_nonneg zero_le_one).mp (c.R.norm_row_le _) _⟩

def gate (g : AbsGal ℚ) : c.Mat :=
  of fun i j => c.mark (c.bar i * g) j

def indexChange : (c.R.ι → c.K) ≃ₗ[c.K] (c.Index → c.K) :=
  .funCongrLeft _ _ c.idx

theorem point_bar (i : c.Index) :
    c.indexChange (c.R.row (c.bar i)) = Pi.single i 1 := by
  classical
  funext j
  change c.R.row _ _ = _
  simp [bar, c.R.row_frame, Pi.single_apply]

theorem mark_bar (i j : c.Index) :
    c.mark (c.bar i) j = (1 : c.Mat) j i := by
  apply Subtype.ext
  change c.indexChange (c.R.row _) j = _
  rw [point_bar, Pi.single_apply, Matrix.one_apply]
  split <;> rfl

def view : (c.R.ι → c.K) ≃ₗ[c.K] (c.Index → c.K) :=
  c.R.gram.trans c.indexChange

theorem view_row (h : AbsGal ℚ) (i : c.Index) :
    c.view (c.R.row h) i = c.R.coeff (c.bar i * h) := by
  simpa only [Rows.col, inv_inv] using! c.R.col_apply h⁻¹ (c.idx i)

private theorem gate_view_row (g h : AbsGal ℚ) :
    c.castMat (c.gate g) *ᵥ c.view (c.R.row h) = c.view (c.R.row (g * h)) := by
  funext i
  rw [view_row, ← mul_assoc, ← c.R.dot_gram]
  exact c.idx.sum_comp (fun j => c.R.row (c.bar i * g) j * c.R.gram (c.R.row h) j)

theorem view_act (g : AbsGal ℚ) (v : c.R.ι → c.K) :
    c.view (c.R.act g v) = c.castMat (c.gate g) *ᵥ c.view v := by
  have : c.view.toLinearMap.comp (c.R.act g) =
      (toLin' (c.castMat (c.gate g))).comp c.view.toLinearMap :=
    c.R.row_ext fun h => by
      rw [LinearMap.comp_apply, c.R.act_row]
      exact (c.gate_view_row g h).symm
  exact LinearMap.congr_fun this v

theorem gate_one : c.gate 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [gate, of_apply, mul_one, mark_bar, one_apply, one_apply]
  simp only [eq_comm]

theorem gate_mul (g h : AbsGal ℚ) : c.gate (g*h) = c.gate g * c.gate h := by
  apply c.castMat_inj
  rw [map_mul]
  refine ext_of_mulVec_single fun i => ?_
  rw [← c.view.apply_symm_apply (Pi.single i 1), ← mulVec_mulVec, ← view_act,
    ← view_act, ← view_act, map_mul]
  rfl

def door : AbsGal ℚ →* c.Mat where
  toFun := c.gate
  map_one' := c.gate_one
  map_mul' := c.gate_mul

theorem continuous_gate (i j : c.Index) : Continuous (fun g => c.gate g i j) :=
  (((continuous_apply (c.idx j)).comp c.R.continuous_row).comp
    (continuous_const.mul continuous_id)).subtype_mk _

/-- Gram matrix. -/
def α : c.Mat := of fun i j => c.coeff (c.bar i * c.bar j)

def dual : (c.Index → c.K) ≃ₗ[c.K] (c.Index → c.K) :=
  c.indexChange.symm.trans c.view

theorem castMat_α : c.castMat c.α = LinearMap.toMatrix' c.dual.toLinearMap := by
  refine Matrix.ext fun i j => ?_
  rw [LinearMap.toMatrix'_apply, ← c.point_bar]
  change c.R.coeff _ = c.view (c.indexChange.symm _) i
  rw [LinearEquiv.symm_apply_apply, view_row]

/-- Matrix with all columns equal to row g. -/
def propMat (g : AbsGal ℚ) : c.Mat := of fun i _ => c.mark g i

def post (i : c.Index) (l : AbsGal ℚ) : c.Mat :=
  c.propMat (c.bar i * l)⁻¹

theorem prompt (i j : c.Index) (g l : AbsGal ℚ) :
    (c.gate g * c.α * c.post i l) i j = c.coeff (g * l⁻¹) := by
  apply Subtype.ext
  let h := (c.bar i * l)⁻¹
  change c.castMat (_ * _ * _) i j = c.R.coeff _
  rw [map_mul, map_mul]
  change ((_ * _ : Matrix c.Index c.Index c.K) *ᵥ c.indexChange (c.R.row h)) i = _
  rw [← mulVec_mulVec, castMat_α, LinearMap.toMatrix'_mulVec]
  change (_ *ᵥ c.view (c.indexChange.symm _)) i = _
  rw [LinearEquiv.symm_apply_apply, gate_view_row, view_row, c.R.coeff_comm]
  dsimp [h]
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_right]

end Core

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
