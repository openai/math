module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height

/-!
# Norm and height budgets for commands

Copying entries through an affine polynomial action: the source bound a
gives the bound d(a + log(1+N)) on logs, for local size (archimedean) or
logarithmic affine height. Here d is degree and N the number of variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox PolyAction Fintype
open Real (log exp)
open scoped Kronecker

namespace MatrixApprox
open Arith Emb

variable {K m n I J X Y σ τ : Type*}
variable {a b : ℝ}

/-- Entry from A, zero or one. -/
inductive Pin [Zero K] [One K] (A : Matrix m n K) : K → Prop where
  | zero : Pin A 0
  | one : Pin A 1
  | entry (i j) : Pin A (A i j)

/-- Copied through a polynomial action (or zero or one). -/
inductive ViaAffine (σ τ : Type*) [Fintype σ] (d : ℕ) [CommSemiring K] (A : Matrix m n K) :
    K → Prop where
  | zero : ViaAffine σ τ d A 0
  | one : ViaAffine σ τ d A 1
  | coeff (M : Matrix τ σ K) (u : τ → K)
    (_ : ∀ i j, Pin A (M i j)) (_ : ∀ i, Pin A (u i)) (p q) :
    ViaAffine σ τ d A (affMat d M u p q)

variable [Fintype σ] {d : ℕ}

lemma MatSmall.viaAffine [NormedField K] {A : Matrix m n K} {B : Matrix I J K}
    (h : MatSmall a A) (ha : 0 ≤ a) (hb : ∀ i j, ViaAffine σ τ d A (B i j)) :
    MatSmall (d * (log (card σ + 1) + a)) B := by
  have ha1 := Real.one_le_exp ha
  have hh {z} (hz : Pin A z) : ‖z‖ ≤ exp a := by
    cases hz
    · rw [norm_zero]; exact Real.exp_nonneg _
    · rw [norm_one]; exact ha1
    · apply h
  intro i j
  have hz := hb i j
  generalize B i j = z at *
  cases hz with
  | zero => rw [norm_zero]; exact Real.exp_nonneg _
  | one =>
    rw [norm_one]
    apply Real.one_le_exp
    exact mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by simp)) ha)
  | coeff M u hM hu p q =>
    rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
    exact norm_affMat_le ha1 (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q

variable [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

lemma MatHeight.viaAffine {A : X → Matrix m n K} {B : X → Matrix I J K}
    (h : MatHeight a A) (hb : ∀ x i j, ViaAffine σ τ d (A x) (B x i j)) :
    MatHeight (d * (log (card σ + 1) + a)) B := by
  obtain ⟨f,hf,h⟩ := h
  have hn : 0 ≤ log (card σ + 1) := Real.log_nonneg (by simp)
  have g := ((Budget.arch hn).add hf).const_mul (Nat.cast_nonneg (α := ℝ) d)
  refine ⟨_,g, fun v x i j => ?_⟩
  have hv := Real.one_le_exp (hf.nonneg v)
  have hh {z} (hz : Pin (A x) z) : v.abv z ≤ exp (f v) := by
    cases hz
    · rw [map_zero]; exact Real.exp_nonneg _
    · rw [map_one]; exact hv
    · apply h
  have hz := hb x i j
  generalize B x i j = z at *
  cases hz with
  | zero => rw [map_zero]; exact Real.exp_nonneg _
  | one => rw [map_one]; exact Real.one_le_exp (g.nonneg v)
  | coeff M u hM hu p q =>
    simp only [Real.exp_nat_mul, arch]
    split
    · rw [Real.exp_add, Real.exp_log (by positivity)]
      refine seminorm_affMat_le (by simp) (one_le_mul_of_one_le_of_one_le (by simp) hv)
        (fun i => ?_) p q
      rw [add_mul, one_mul]
      refine add_le_add ?_ (hh (hu i))
      exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hh (hM i j))).trans (by simp)
    · rw [zero_add]
      exact seminorm_affMat_nonarch_le (v.isNonarchimedean ‹_›) (by simp)
        hv (fun i j => hh (hM i j)) (fun i => hh (hu i)) p q

lemma MatHeight.sumElim {A : X → Matrix m n K} {B : Y → Matrix m n K}
    (h : MatHeight a A) (h' : MatHeight b B) : MatHeight (a+b) (Sum.elim A B) := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  refine ⟨_,hf.add hg, ?_⟩
  rintro v (x|y) i j
  · exact (h v x i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg.nonneg v)))
  · exact (h' v y i j).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf.nonneg v)))

end MatrixApprox

namespace Exponential.Lift
variable {m n K : Type*} [CommSemiring K]

namespace Book
variable (b : Book)

/-- Copied through an affine polynomial action with parameters of this book. -/
abbrev Via (A : Matrix m n K) :=
  ViaAffine (b.σ ⊕ b.τ) (b.σ ⊕ b.τ) b.d A

lemma via_act {A : Matrix m n K}
    {g : Matrix b.σ b.σ K} {ℓ : Matrix b.τ b.σ K} {t : K}
    {u : b.σ → K} {v : b.τ → K}
    (hg : ∀ i j, Pin A (g i j)) (hℓ : ∀ i j, Pin A (ℓ i j)) (ht : Pin A t)
    (hu : ∀ i, Pin A (u i)) (hv : ∀ i, Pin A (v i))
    (p q) : b.Via A (b.act g ℓ t u v p q) := by
  by_cases hp : b.Good p
  · rw [b.act_good _ _ _ _ _ hp]
    by_cases h : b.raw g ℓ t u v p q = 0
    · rw [h]; exact .zero
    have hq := (b.support g ℓ t u v hp (b.powers q) (MvPolynomial.mem_support_iff.mpr h)).1
    refine ViaAffine.coeff (b.lin g ℓ t) (Sum.elim u v) ?_ ?_ ⟨_,hp⟩ ⟨_,hq⟩
    · rintro (i|i) (j|j)
      · exact hg i j
      · exact Pin.zero
      · exact hℓ i j
      · simp [lin, one_apply]; split <;> [exact ht; exact Pin.zero]
    · rintro (i|i) <;> [exact hu i; exact hv i]
  · rw [b.act_bad _ _ _ _ _ hp, one_apply]
    split
    · exact .one
    · exact .zero
end Book

namespace Layout
variable (L : Layout) {H : Type} [DecidableEq H]

private lemma pin_one {a : Type*} [DecidableEq a] {A : Matrix m n K} (i j : a) :
    Pin A ((1 : Matrix a a K) i j) := by
  rw [one_apply]; split <;> [exact .one; exact .zero]

private lemma pin_copies {a : Type*} [DecidableEq a] {A : Matrix m n K}
    (i : a × m) (j : a × n) : Pin A ((1 ⊗ₖ A) i j) := by
  simp [one_apply]
  split <;> [exact .entry ..; exact .zero]

lemma via_rawX {p : L.PadRule K}
    (hp : ∀ z i j, L.padAll p z i j = 0 ∨ L.padAll p z i j = 1)
    (dx : H → L.XDir L.Zn) (r : L.Shear K) (i j) :
    L.book.Via r (L.rawX p dx r i j) := by
  rw [rawX, route_apply]
  split
  · rw [xBlock, kroneckerMap_apply]
    rcases hp (dx j.2.2 * j.2.1.2) i.1.2 j.1.2 with h | h
    · rw [h, mul_zero]; exact .zero
    rw [h, mul_one]
    apply L.book.via_act pin_one pin_copies .one (fun _ => Pin.zero) (fun _ => Pin.zero)
  · exact .zero

lemma via_rawY (dy : H → L.YDir L.Zn) (v : L.YDir K) (i j) :
    L.book.Via v (L.rawY dy v i j) := by
  rw [rawY, route_apply]
  simp [yBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_one (fun _ _ => Pin.zero) .one _ (fun _ => Pin.zero)
    exact fun k => Pin.entry k.2 k.1
  all_goals exact .zero

lemma System.via_refH {L : Layout} (S : L.System) (a : GL L.V ℤ) (g : Equiv.Perm H) (i j) :
    L.book.Via (S.lin a) (S.refH a g i j) := by
  rw [System.refH, route_apply]
  simp [HB, hBlock, one_apply]
  split_ifs
  · apply L.book.via_act pin_copies (fun _ _ => Pin.zero) .one
      (fun _ => Pin.zero) (fun _ => Pin.zero)
  all_goals exact .zero

lemma card_XY :
    card L.XY = L.n ^ (card L.Lens * card L.V + card L.V * card L.Col) := by
  rw [card_prod, pow_add, card_congr (Matrix.of (m := L.Lens)).symm,
    card_congr (Matrix.of (m := L.V)).symm]
  simp only [card_fun, Zn, ZMod.card, pow_mul']

end Layout
end Exponential.Lift
end OAI.NumberTheory.Transcendence
