module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Hop
public import OAI.NumberTheory.Langlands.LatticeModifications.RowPivot.Pivot
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.Witt.Laurent.Order

/-!
# Shrinking negative valuation in a single row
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

private lemma total_laurent : RowPivot.Total (Laurent.of : A →+* L) := by
  have key {x y : L} (le : y.ord ≤ x.ord) : ∃ a, x = Laurent.of a * y := by
    by_cases hy : y = 0
    · exact ⟨0,by simpa [hy] using le⟩
    obtain ⟨m,hm⟩ := Laurent.exists_ord_eq hy
    rw [hm] at le
    have hx : (x * y⁻¹).Fil 0 := by
      rw [← Laurent.le_ord_iff,Laurent.ord_mul,Laurent.ord_inv_of_ord hm,← add_neg_cancel m,
        WithTop.coe_add]
      exact add_le_add_left le _
    obtain ⟨a,ha⟩ := Laurent.fil_zero_iff.mp hx
    exact ⟨a,by rw [ha,mul_assoc,inv_mul_cancel₀ hy,mul_one]⟩
  intro x y
  exact (le_total ..).imp key key

private def SingleRow (x : G) (e : E) (i j : Fin n) :=
  ∀ k, k ≠ j → matrix x e i k = 0

private lemma single_row (x : G) (e : E) (i j : Fin n) :
    ∃ u : Gauge n E A, SingleRow (x * laurent u) e i j := by
  obtain ⟨b,-,hb⟩ := RowPivot.pivot _ total_laurent
    (Matrix.of fun l (_ : Fin n) => matrix x e i l) (· ≠ j)
  let c : (Matrix (Fin n) (Fin n) A)ˣ := {
    val := b.val.transpose
    inv := (b⁻¹).val.transpose
    val_inv := by rw [← Matrix.transpose_mul]; simp
    inv_val := by rw [← Matrix.transpose_mul]; simp }
  refine ⟨fun _ => c, fun k hk => ?_⟩
  rw [map_mul,Pi.mul_apply,Matrix.mul_apply,← hb k hk j (by simp),Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Uniform `p`-adic row depth. -/
def RowFil (x : G) (e : E) (i : Fin n) (a : ℤ) := ∀ j, (matrix x e i j).Fil a

variable {x : Gauge n E (Laurent p k)} {e : E} {i j : Fin n} {a b : ℤ}

lemma RowFil.move (h : RowFil x e i a) (u : Gauge n E A) :
    RowFil (x * laurent u) e i a := by
  intro j
  rw [map_mul, Pi.mul_apply, Matrix.mul_apply]
  apply Laurent.fil_sum
  intro k _
  rw [← add_zero a]; exact (h k).mul (Laurent.fil_of (matrix u e k j))

private lemma SingleRow.inv (h : SingleRow x e i j) (bad : ¬ RowFil x e i 0) :
    RowFil x⁻¹ e j 1 := by
  have hd : ¬ (matrix x e i j).Fil 0 := fun hfil => bad (fun k => by
    obtain rfl|ne := eq_or_ne k j
    · exact hfil
    · rw [h k ne]; exact Laurent.zero_fil _)
  have hn : matrix x e i j ≠ 0 := fun he => hd (he ▸ Laurent.zero_fil 0)
  obtain ⟨m,hm⟩ := Laurent.exists_ord_eq hn
  rw [← Laurent.le_ord_iff,hm,WithTop.coe_le_coe] at hd
  intro k
  have he := congrArg (fun z => z e i k) (matrix_mul_matrix_inv x)
  rw [Pi.mul_apply,Matrix.mul_apply,Finset.sum_eq_single j
    (fun l _ hl => by rw [h l hl,zero_mul]) (by simp)] at he
  rw [← inv_mul_cancel_left₀ hn (matrix x⁻¹ e j k), he,
    Pi.one_apply,Matrix.one_apply]
  split
  · rw [mul_one, ← Laurent.le_ord_iff, Laurent.ord_inv_of_ord hm,
      WithTop.coe_le_coe]
    omega
  · rw [mul_zero]; exact Laurent.zero_fil _

section

variable [NeZero n]

private def first (e : E) : Step n E := ⟨e,true,1,by decide,Nat.pos_of_ne_zero (NeZero.ne n)⟩

private def shr (e : E) : G := (first e).diag (Laurent.pu p k)

private lemma matrix_shr [DecidableEq E] (d e : E) :
    matrix (shr d : G) e =
      Matrix.diagonal fun i => if e = d ∧ i = 0 then (p : L) else 1 := by
  rw [shr,Step.matrix_diag]; simp [first]

private lemma matrix_inv_shr [DecidableEq E] (d e : E) :
    matrix (shr d : G)⁻¹ e =
      Matrix.diagonal fun i => if e = d ∧ i = 0 then (p : L)⁻¹ else 1 := by
  rw [shr, ← Step.diag_rev,Step.matrix_diag]; simp [first]

private lemma pFil : (p : L).Fil 1 := by rw [← Laurent.le_ord_iff,Laurent.ord_p]; exact le_rfl

private lemma RowFil.shr (hx : RowFil x e i a) (d : E) :
    RowFil (x * shr d) e i a := by
  classical
  intro j
  rw [map_mul,Pi.mul_apply,matrix_shr,Matrix.mul_diagonal]
  split
  · exact ((hx j).mul pFil).weaken (by omega)
  · rw [mul_one]; exact hx j

private lemma SingleRow.shr (h : SingleRow x e i 0) (hx : RowFil x e i a) :
    RowFil (x * shr e) e i (a+1) := by
  classical
  intro j
  rw [map_mul,Pi.mul_apply,matrix_shr,Matrix.mul_diagonal]
  split
  · exact (hx j).mul pFil
  · rename_i hn
    rw [h j (fun he => hn ⟨rfl,he⟩),zero_mul]
    exact Laurent.zero_fil _

private lemma inv_shr (hx : (matrix x⁻¹).Fil b) (hb : b ≤ 0)
    (hi : RowFil x⁻¹ e 0 1) : (matrix (x * shr e)⁻¹).Fil b := by
  classical
  have hp : (p : L)⁻¹ |>.Fil (-1) := by
    rw [← Laurent.le_ord_iff,Laurent.ord_inv_of_ord Laurent.ord_p]
  intro d i j
  rw [mul_inv_rev,map_mul, Pi.mul_apply,matrix_inv_shr,Matrix.diagonal_mul]
  split
  · rename_i hd
    rcases hd with ⟨rfl,rfl⟩
    exact (hp.mul (hi j)).weaken (by omega)
  · rw [one_mul]; exact hx d i j

end

lemma shrink_row (hx : RowFil x e i a) (ha : a < 0)
    (hi : (matrix x⁻¹).Fil b) (hb : b ≤ 0) :
    ∃ y : G, RowFil y e i (a+1) ∧
      (∀ d j c, RowFil x d j c → RowFil y d j c) ∧
      (matrix y⁻¹).Fil b ∧ Hop (Laurent.pu p k) (mk A x) (mk A y) 1 := by
  let : NeZero n := ⟨(Nat.zero_le i.val).trans_lt i.isLt |>.ne'⟩
  obtain ⟨u,hu⟩ := single_row x e i 0
  have hi' : (matrix (x * laurent u)⁻¹).Fil b := by
    rw [mul_inv_rev,map_mul,← zero_add b,← map_inv,matrix_laurent]
    exact (MatFamily.fil_laurent _).mul hi
  have hm := mk_mul_map x u
  change mk A (x * laurent u) = mk A x at hm
  by_cases good : RowFil (x * laurent u) e i 0
  · exact ⟨_, fun j => (good j).weaken (by omega),
      fun _ _ _ h => h.move u, hi', by rw [hm]; constructor⟩
  · exact ⟨_, hu.shr (hx.move u), fun _ _ _ h => (h.move u).shr e,
      inv_shr hi' hb (hu.inv good), Hop.edge (s := first e) ⟨_,hm,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
