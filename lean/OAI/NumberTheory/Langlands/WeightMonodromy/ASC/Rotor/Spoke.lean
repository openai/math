module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Encoding
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix dial

Make recipe knobs from a matrix representation. On the hot register,
a square matrix of digits, apply the representation at inverse label
to every column. Comparing knobs at labels h and h·F and reading the
diagonal pulse therefore gives the trace at F.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] {Q : ℕ}

section
variable (ι Q)

/-- View a hot word as a matrix. -/
def square : (ι × ι → ZMod Q) ≃+ Matrix ι ι (ZMod Q) where
  toFun v := Matrix.of fun i j => v (i,j)
  invFun v p := v p.1 p.2
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Multiply the hot word on the left. -/
def spin : Matrix ι ι (ZMod Q) →+ ((ι × ι → ZMod Q) →+ (ι × ι → ZMod Q)) where
  toFun m :=
    { toFun := fun v => (square ι Q).symm (m * square ι Q v)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    simp
  map_add' := by
    intro m n
    apply AddMonoidHom.ext
    intro v
    simp [add_mul]

end

variable (ρ : G →* Matrix ι ι (ZMod Q))

theorem square_spin (m : Matrix ι ι (ZMod Q)) (v : ι × ι → ZMod Q) :
    square ι Q (spin ι Q m v) = m * square ι Q v :=
  (square ι Q).apply_symm_apply _

/-- Knob at g, using the matrix at g⁻¹. -/
def spoke (g : G) : Knob (ι × ι) Q where
  toFun := spin ι Q (ρ g⁻¹)
  invFun := spin ι Q (ρ g)
  map_add' := map_add _
  left_inv v := by
    apply (square ι Q).injective
    simp only [square_spin]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  right_inv v := by
    apply (square ι Q).injective
    simp only [square_spin]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem pulse_spoke (g h : G) :
    pulse (spoke ρ g) (spoke ρ h) = (ρ (h⁻¹ * g)).trace := by
  change (square ι Q (spin ι Q (ρ h⁻¹) (spin ι Q (ρ g) (eye ι Q)))).trace = _
  have hs : square ι Q (eye ι Q) = 1 := by
    ext i j
    rw [Matrix.one_apply]; rfl
  rw [square_spin, square_spin, hs, mul_one, ← map_mul]

theorem pulse_contact (g h f : G) (hit : ∃ z, g = h * (z * f * z⁻¹)) :
    pulse (spoke ρ g) (spoke ρ h) = (ρ f).trace := by
  obtain ⟨z, rfl⟩ := hit
  rw [pulse_spoke, inv_mul_cancel_left, map_mul, Matrix.trace_mul_comm,
    ← map_mul, inv_mul_cancel_left]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (ρ : ZpMatRep ℓ (AbsGal ℚ) ι) {n : ℕ} (K : GField)
  (a : K.G →* Matrix ι ι (ZMod (ℓ^n)))

theorem encoding_make (ha : ∀ σ, a (K.proj σ) = ρ.red n σ) (hn : 0 < n)
    {I : Type} (w : Mixing (ι × ι) (ℓ ^ n) I) (hw : ∀ i, 0 < w.d i) :
    Encoding ρ n K (w.make (spoke a)) := by
  have : Fact (1 < ℓ ^ n) := ⟨one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt hn.ne'⟩
  refine { n_pos := hn, kill := ?_, kill_tip := ?_, card := ?_, card_tip := ?_,
           carries := fun h => by rw [← ha, ← ha, h], linear := ?_ }
  · intro x; exact ZModModule.char_nsmul_eq_zero _ (x : ι × ι → ZMod _)
  · intro i x; exact ZModModule.char_nsmul_eq_zero _ (x : Fin (w.d i) → ZMod _)
  · exact Finite.one_lt_card (α := ι × ι → ZMod (ℓ ^ n))
  · intro i
    have : Nonempty (Fin (w.d i)) := ⟨⟨0, hw i⟩⟩
    exact Finite.one_lt_card (α := Fin (w.d i) → ZMod (ℓ ^ n))
  · refine ⟨spin ι (ℓ ^ n), fun σ => ?_⟩
    change spin _ _ (a (K.proj σ)⁻¹⁻¹) = _
    rw [inv_inv, ha]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
