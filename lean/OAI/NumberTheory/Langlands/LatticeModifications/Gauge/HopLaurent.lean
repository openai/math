module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.RowShrink

/-!
# Length bound to Laurent gauges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

open _root_.OAI.NumberTheory.Langlands.Witt AG Coset

variable {p n : ℕ} [Fact p.Prime] {E k : Type}
  [Field k] [PerfectRing k p] [ZeroCast k p]

local notation "A" => WittVector p k
local notation "L" => Laurent p k
local notation "G" => Gauge n E (Laurent p k)

variable [Fintype E] {x : Gauge n E (Laurent p k)} {b : ℤ}

private lemma shrink_all {a : ℤ} (ha : a < 0) (hb : b ≤ 0)
    (hx : (matrix x).Fil a) (hi : (matrix x⁻¹).Fil b) :
    ∃ y : G, (matrix y).Fil (a+1) ∧ (matrix y⁻¹).Fil b ∧
      Hop (Laurent.pu p k) (mk A x) (mk A y) (Fintype.card E * n) := by
  classical
  have aux (s : Finset (E × Fin n)) :
      ∃ y : G, (matrix y).Fil a ∧ (matrix y⁻¹).Fil b ∧
        (∀ e i, (e,i) ∈ s → RowFil y e i (a+1)) ∧
        Hop (Laurent.pu p k) (mk A x) (mk A y) s.card := by
    induction s using Finset.induction with
    | empty => exact ⟨x,hx,hi,by simp,.refl _⟩
    | @insert j s hj ih =>
      obtain ⟨e,i⟩ := j
      obtain ⟨y,hy,hyi,hs,hxy⟩ := ih
      obtain ⟨z,hz,h,hzi,hyz⟩ := shrink_row (hy e i) ha hyi hb
      rw [Finset.card_insert_of_notMem hj]
      refine ⟨z,fun d j => h d j a (hy d j),hzi,fun d j hd => ?_,hxy.trans hyz⟩
      rcases Finset.mem_insert.mp hd with he|hs'
      · cases he; exact hz
      · exact h d j _ (hs d j hs')
  obtain ⟨y,-,hi,hs,h⟩ := aux Finset.univ

  exact ⟨y,fun e i => hs e i (Finset.mem_univ _),hi, by simpa using h⟩

private lemma shrink_zero {m : ℕ} (hb : b ≤ 0)
    (hx : (matrix x).Fil (-m)) (hi : (matrix x⁻¹).Fil b) :
    ∃ y : G, (matrix y).Fil 0 ∧ (matrix y⁻¹).Fil b ∧
      Hop (Laurent.pu p k) (mk A x) (mk A y) (Fintype.card E * n * m) := by
  induction m generalizing x with
  | zero => exact ⟨x,by simpa,hi,.refl _⟩
  | succ m ih =>
    obtain ⟨y,hy,hi,hxy⟩ := shrink_all (by omega) hb hx hi
    obtain ⟨z,hz,hzi,hyz⟩ := ih (hy.weaken (by omega)) hi
    rw [Nat.mul_succ,add_comm]
    exact ⟨z,hz,hzi,hxy.trans hyz⟩

lemma Bounded.hop {a} (h : Bounded x a) :
    Hop (Laurent.pu p k) (mk A 1) (mk A x) (2 * n * a.toNat * Fintype.card E) := by
  have hx := h.weaken (show a ≤ (a.toNat : ℤ) by omega)
  obtain ⟨y,hy,hi,hxy⟩ := shrink_zero (by omega) hx.1 hx.2
  obtain ⟨z,hz,hzi,hyz⟩ := shrink_zero le_rfl hi (by simpa)
  have hz' : Bounded z 0 := by rw [Bounded,neg_zero]; exact ⟨hz,hzi⟩
  obtain ⟨z,rfl⟩ := bounded_zero_iff.mp hz'
  have he : mk A (laurent z) = mk A 1 := by
    rw [← one_mul (laurent z)]
    exact mk_mul_map 1 z
  rw [he] at hyz
  have hy' := hyz.symm.home_inv
  rw [inv_inv] at hy'
  exact (hy'.trans hxy.symm).mono (le_of_eq (by ring))

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
