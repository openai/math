module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
public import Mathlib.Basic.Real.Basic

/-! # Billing a graph over a valuation ring -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse
open AG

variable {p : ℕ} [Fact p.Prime] {D b n : ℕ}
    {A : Type} [CommRing A]

/-- Real-valued nonnegative cost (value at 0 is a dummy). -/
structure Cost (v : A → ℝ) : Prop where
  nonneg {x} : x ≠ 0 → 0 ≤ v x
  mul {x y} : x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y

/-- Coordinates for a step. -/
structure StepCoords (r : ℕ) (L M : Lat p n A) where
  map : L.sub →ₛₗ[WittVector.constantCoeff (p := p) (R := A)] (Fin r → A)
  surj : Function.Surjective map
  ker (a : L.sub) : map a = 0 ↔ a.1 ∈ M.sub

/-- Comparator bill: compatible coordinates carrying an inclusion to a
matrix of nonzero determinant with given cost. -/
structure Bill (r : ℕ) {L M : Lat p n A} (h : L ≤ M) (L' M' : Lat p n A)
    (v : A → ℝ) (c : ℝ) where
  src : StepCoords r L L'
  tgt : StepCoords r M M'
  matrix : Matrix (Fin r) (Fin r) A
  compat (a : L.sub) : tgt.map ⟨_,h a.2⟩ = matrix.mulVec (src.map a)
  det_ne : matrix.det ≠ 0
  cost : v matrix.det = c

namespace Sig

/-- Discounted costs with carry: the extra (carry) successor is top. -/
structure Budget (s : Sig b n) (q : ℝ) where
  fee : s.State → Fin (2*b) → ℝ
  fee_nonneg (i j) : 0 ≤ fee i j
  gain : s.State → ℝ
  nonneg (i) : 0 ≤ gain i
  recurs (i) : gain i = (∑ j, fee i j) + q⁻¹ * (gain ⊤ + ∑ j, gain (s.go i j))

namespace Budget
variable {s : Sig b n} {q : ℝ} (B : s.Budget q)

/-- Normalized cost, i.e. section cost divided by power
when the root line class is q/(q-1) times det(N/M). -/
def normal : ℝ := (q - (2*b+1)) / (q - 1) * B.gain ⊤

lemma fee_le (hq : 0 ≤ q) (i j) : B.fee i j ≤ B.gain i := by
  rw [B.recurs]
  apply le_add_of_le_of_nonneg
  · exact Finset.single_le_sum (f := B.fee i) (fun _ _ => B.fee_nonneg ..)
      (Finset.mem_univ j)
  · exact mul_nonneg (inv_nonneg.mpr hq)
      (add_nonneg (B.nonneg _) (Finset.sum_nonneg (fun _ _ => B.nonneg _)))

lemma gain_go (hq : 0 < q) (i j) : B.gain (s.go i j) ≤ q * B.gain i := by
  rw [← inv_mul_le_iff₀ hq, B.recurs i]
  apply le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => B.fee_nonneg ..)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq.le)
  exact le_add_of_nonneg_of_le (B.nonneg _)
    (Finset.single_le_sum (f := fun j => B.gain (s.go i j))
      (fun _ _ => B.nonneg _) (Finset.mem_univ j))

lemma gain_le (hq : 1 ≤ q) (i) : B.gain i ≤ q^n * B.gain ⊤ := by
  have pos : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨w,hw,rfl⟩ := s.reach i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq hw) (B.nonneg _))
  clear hw
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [run_cons, List.length_cons, pow_succ', mul_assoc]
    exact (B.gain_go pos ..).trans (mul_le_mul_of_nonneg_left ih pos.le)

end Budget
end Sig

variable [ZeroCast A p] [PerfectRing A p]

/-- Graph with billing information. -/
structure Pair.Price (x : Pair p D n A) (s : Sig b n) (v : A → ℝ) where
  graph : x.Graph s
  budget : s.Budget ((p:ℝ)^D)
  bill (i j) : Bill (s.rank (s.go i j))
    (show graph.C i j.castSucc ≤ graph.U i j from graph.enter i j)
    (graph.C i j.succ) (x.rail b j.succ) v (budget.fee i j)

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
