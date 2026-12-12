module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Stability
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Step
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit

/-!
# Steering in wire coordinates

Rotors act on labels. We also express them as turns, using the
**inverse transpose** rotation of the twin. This wire matrix
is again obtained from a 2×2 matrix and hence commutes with
horizontal matrices (from the other factor). In this file we derive the
wire matrix description by arrows. See also `Return.Twin` for conventions.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Matrix MovingFlags Growth LimitState Register
open scoped Alphabet

variable {ι α β : Type}

namespace Twin

/-! ## Horizontal matrices -/

def across {R : Type*} [Zero R] (A : Matrix β α R) :
    Matrix (β ⊕ β) (α ⊕ α) R :=
  fromBlocks A 0 0 A

variable {u : Ultrafilter ι}

lemma across_all {r : LogScale u} {q} {A : Matrix β α (UltraGerm u ℂ)}
    (h : r.All q A) : r.All q (across A) := by
  rintro (i|i) (j|j)
  exacts [h i j, r.good_zero, r.good_zero, h i j]

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma across_gl {r : LogScale u} {q} {A : Matrix β α (UltraGerm u ℂ)} {B : Matrix α β (UltraGerm u ℂ)}
    (h : r.TwoWay q A B) :
    r.TwoWay q (across A) (across B) :=
  ⟨h.toInversePair.fromBlocks h.toInversePair, across_all h.fwd, across_all h.bwd⟩

omit [Fintype α] in
@[simp] lemma across_scalar (z : UltraGerm u ℂ) :
    across (z • (1 : Matrix α α (UltraGerm u ℂ))) = z • (1 : Matrix (α ⊕ α) (α ⊕ α) (UltraGerm u ℂ)) := by
  ext i j
  cases i <;> cases j <;> simp [across, Matrix.one_apply]

/-! ## Wire matrix -/

variable (u)
variable (α)

def signal : (ι → GaussianGL) →* Matrix (Fin 2) (Fin 2) (UltraGerm u ℂ) where
  toFun g := matrixGerm u (fun i => (g i).1.map GaussianInt.toComplex)
  map_one' := by simp [matrixGerm_one]
  map_mul' g h := by simp [Matrix.map_mul, matrixGerm_mul]

lemma flicker_mat (A : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    matrixGerm u (fun i => mat α (A i)) = mat α (matrixGerm u A) := by
  ext i j
  cases i <;> cases j <;> simp [mat_apply, matrixGerm_apply, scalar_apply, diagonal_apply] <;>
    split <;> rfl

lemma mat_all {r : LogScale u} {q} {A : Matrix (Fin 2) (Fin 2) (UltraGerm u ℂ)}
    (h : r.All q A) : r.All q (mat α A) := by
  rintro (i|i) (j|j) <;> simp [mat_apply, scalar_apply, diagonal_apply] <;>
    split <;> first | apply h | exact r.good_zero

/-- Inverse transpose. This acts in **wire** coordinates. -/
def wire : (ι → GaussianGL) →* Matrix (α ⊕ α) (α ⊕ α) (UltraGerm u ℂ) where
  toFun g := mat α (signal u g⁻¹)ᵀ
  map_one' := by simp
  map_mul' _ _ := by simp

lemma wire_flicker (g : ι → GaussianGL) :
    wire α u g = matrixGerm u (fun i => ((mat α (g i)⁻¹.val).map GaussianInt.toComplex)ᵀ) := by
  change mat α (matrixGerm u (fun i => (g i)⁻¹.val.map GaussianInt.toComplex))ᵀ = _
  rw [← transpose_mat, ← flicker_mat]
  simp_rw [map_mat]
  rfl

variable {α u}

lemma interchange (g : ι → GaussianGL) (A : Matrix β α (UltraGerm u ℂ)) :
    wire β u g * across A = across A * wire α u g :=
  mat_interchange _ (signal u g⁻¹)ᵀ A

lemma wire_wide {M : DigitScale ι} {g : ι → GaussianGL} (h : BoundedGaussianGL M g) :
    M.WideGL (wire α M.U g) (wire α M.U g⁻¹) := by
  constructor
  · exact ⟨by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one],
      by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]⟩
  · exact mat_all α _ (A := (signal M.U g⁻¹)ᵀ) fun i j => h.2 j i
  · change M.Wide (mat α (signal M.U g⁻¹⁻¹)ᵀ)
    rw [inv_inv]
    exact mat_all α _ fun i j => h.1 j i

end Twin

open Twin

variable {B : ScaledFamily ι} {n : ι → ℕ} [StateSpace.Facts] [Fintype α] [DecidableEq α]
local notation "X" => Register B n (α ⊕ α)

theorem wire_arrow (g : ι → GaussianGL) (x y : X) :
    Arrow (wire α B.U g) x y ↔ rotor g x ≤ y := by
  rw [wire_flicker, arrow_flicker, rotor]
  simp_rw [← rotorAdd_toEquiv]
  rw [relabel_le (.addEquiv _)]
  congr! 3
  funext a
  rw [transpose_transpose, ComplexDigits.round_Gaussian, ← spin_apply, ← rotorAct_eq, map_inv]
  rfl

theorem wire_arrow_inv (g : ι → GaussianGL) (x y : X) :
    Arrow (wire α B.U g⁻¹) x y ↔ x ≤ rotor g y := by
  rw [wire_flicker, arrow_flicker, rotor]
  simp_rw [← rotorAdd_toEquiv]
  rw [le_relabel (.addEquiv _)]
  congr! 3
  funext a
  rw [transpose_transpose, ComplexDigits.round_Gaussian, ← spin_apply, ← rotorAct_eq,
      Pi.inv_apply, inv_inv]
  rfl

end OAI.NumberTheory.Transcendence.Schanuel.Return

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register Filter Topology
open scoped Alphabet

variable {ι α : Type}

namespace FullRegister

variable (M : DigitScale ι) [Finite α]

private def markRaw (s : ι → ℕ) :
    StateFamily M.toScaledFamily (fun i => ComplexDigits (M.width i) α) :=
  StateFamily.forward (fun i => ComplexDigits.place 0 (M.width i)) 1
    (StateFamily.anchor M.toScaledFamily (fun i => ComplexDigits (s i) α) 0)

variable [StateSpace.Facts] [DigitScale.Facts]

private def losses (x : FullRegister M α) (d : ι → ℕ) (i : ι) : ℝ :=
  M.weight i *
    (StateSpace.D (markRaw M (M.N + d) i) (x.rep i) + StateSpace.D (x.rep i) (markRaw M (M.N - d) i))

private lemma boxed_losses (x : FullRegister M α) (d : ι → ℕ) :
    Boxed d x ↔ Tendsto (losses M x d) M.U (𝓝 0) := by
  have s (d) : StateFamily.Represents (markRaw M d) (step M.toScaledFamily M.width α d) :=
    (StateFamily.represents_anchor ..).forward (M.quasi_place ..) 1
  rw [Boxed, LimitState.le_def, LimitState.le_def, ← add_eq_zero_iff_of_nonneg (D_nonneg ..) (D_nonneg ..),
    ← (s _).D_eq x.represents, ← x.represents.D_eq (s _)]
  unfold StateFamily.D StateFamily.defect
  rw [← Scale.eval_add]
  exact M.eval_eq_zero_iff

variable {M}

theorem padded_iff_tests (x : FullRegister M α) :
    Padded x ↔ ∀ n : ℕ, Boxed (fun i => M.N i / (n+1)) x := by
  constructor
  · rintro ⟨d,hd,h⟩ n
    apply h.enlarge
    filter_upwards [hd (n+1)] with i hi
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    exact_mod_cast hi
  intro h
  have : CAT.UL.Free M.U := ⟨M.N, M.N_tendsto⟩
  obtain ⟨n, hn, hl⟩ := CAT.UL.diagonal (P := fun n i =>
    |losses M x (fun i => M.N i / (n+1)) i| < 1/((n:ℝ)+1)) (fun n =>
      ((boxed_losses M x _).mp (h n)).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity)))
  refine ⟨fun i => M.N i / (n i + 1), ?_, (boxed_losses ..).mpr ?_⟩
  · intro c
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hn).eventually (eventually_ge_atTop c)]
      with i hi
    have hci : c ≤ (n i : ℝ)+1 := hi.trans (le_add_of_nonneg_right zero_le_one)
    apply le_trans (mul_le_mul_of_nonneg_right hci (Nat.cast_nonneg _))
    exact_mod_cast Nat.mul_div_le (M.N i) (n i + 1)
  · refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn)
    exact hl.mono fun i hi => hi.le

theorem Padded.vgeo {x y : FullRegister M α} (hx : Padded x) (hy : Padded y) (t) :
    Padded (LimitState.vgeo x y t) := by
  rw [padded_iff_tests] at *
  intro n
  exact ⟨le_vgeo (hx n).1 (hy n).1 _, vgeo_le (hx n).2 (hy n).2 _⟩

end FullRegister

open FullRegister

theorem Growth.Disc.padded_of_rim [StateSpace.Facts] [DigitScale.Facts] [Finite α] {M : DigitScale ι}
    {u : (ι → ClosedUnitDisc) → FullRegister M α} (du : Disc u) (h : ∀ z, Padded (u (rim z))) (w) :
    Padded (u w) := by
  rw [padded_iff_tests]
  intro n
  refine ⟨(Disc.const (band_step ..)).le_of_rim du (fun z =>
    ((padded_iff_tests _).mp (h z) n).1) w, ?_⟩
  exact du.le_of_rim (Disc.const (band_step ..)) (fun z =>
    ((padded_iff_tests _).mp (h z) n).2) w

end OAI.NumberTheory.Transcendence.Schanuel
