module

public import OAI.NumberTheory.Vojta.Geometry.Arc.ArcTests

/-!
# Effectivity calculus

We work multiplicatively on costs indexed by the good valuations.
`Eff` means effectiveness up to powering; `Pseudo` means the same
after allotting arbitrarily small positive height budget.
Here we also apply the cheap determinant theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Arc.Data
open Module
variable {k F ι α : Type} [Field k] [Field F] [Algebra k F] (S : Data k F ι α)

open HeightFiltration

abbrev Cost := S.V → F

def height : S.Cost := fun v => S.h v.val

def Eff (f : S.Cost) : Prop :=
  ∃ (n : ℕ) (c : F), 0 < n ∧ c ≠ 0 ∧ ∀ v, f v ^ n * c ∈ S.O' v

def Pseudo (f : S.Cost) : Prop :=
  ∀ k : ℕ, S.Eff (S.height * f ^ k)

lemma eff (f : S.Cost) (c : F) (hc : c ≠ 0)
    (h : ∀ v, f v * c ∈ S.O' v) : S.Eff f :=
  ⟨1, c, Nat.one_pos, hc, by simpa only [pow_one]⟩

lemma eff_one : S.Eff 1 :=
  S.eff _ 1 one_ne_zero (by simp)

lemma eff_height : S.Eff S.height := by
  obtain ⟨n, c, hn, hc, h⟩ := S.big Set.finite_empty
  exact ⟨n, c, hn, hc, fun v => (h v.val).1⟩

section
variable {S} {f g : S.Cost}

lemma Eff.mul (hf : S.Eff f) (hg : S.Eff g) : S.Eff (f * g) := by
  obtain ⟨m, c, hm, hc, h⟩ := hf
  obtain ⟨n, d, hn, hd, h'⟩ := hg
  refine ⟨m * n, c ^ n * d ^ m, Nat.mul_pos hm hn,
    mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd), fun v => ?_⟩
  rw [Pi.mul_apply, mul_pow, mul_mul_mul_comm, pow_mul, pow_mul' (g v), ← mul_pow, ← mul_pow]
  exact mul_mem (pow_mem (h v) _) (pow_mem (h' v) _)

lemma Eff.pow (hf : S.Eff f) (n : ℕ) : S.Eff (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact S.eff_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma Eff.root {n : ℕ} (hn : 0 < n) (hf : S.Eff (f ^ n)) : S.Eff f := by
  obtain ⟨m, c, hm, hc, h⟩ := hf
  exact ⟨n * m, c, Nat.mul_pos hn hm, hc, fun v => by rw [pow_mul]; exact h v⟩

lemma Eff.pseudo (hf : S.Eff f) : S.Pseudo f :=
  fun k => S.eff_height.mul (hf.pow k)

lemma Pseudo.mul (hf : S.Pseudo f) (hg : S.Pseudo g) : S.Pseudo (f * g) := by
  intro k
  apply Eff.root (n := 2) (by decide)
  rw [mul_pow, ← pow_mul, mul_pow, sq, mul_mul_mul_comm]
  exact (hf _).mul (hg _)

lemma Pseudo.pow (hf : S.Pseudo f) (n : ℕ) : S.Pseudo (f ^ n) := by
  intro k
  rw [← pow_mul]
  exact hf _

lemma Pseudo.prod {I : Type*} {s : Finset I} {x : I → S.Cost}
    (h : ∀ i ∈ s, S.Pseudo (x i)) : S.Pseudo (∏ i ∈ s, x i) :=
  Finset.prod_induction _ _ (fun _ _ => Pseudo.mul) S.eff_one.pseudo h

lemma Pseudo.root {n : ℕ} (hn : 0 < n) (hf : S.Pseudo (f ^ n)) : S.Pseudo f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro k
  apply Eff.root hn
  rw [mul_pow, pow_succ S.height, pow_right_comm f, mul_assoc]
  exact (S.eff_height.pow n).mul (hf k)

end

private lemma budget {n : ℕ} (hn : 0 < n) {c : F} (hc : c ≠ 0)
    (hm : ∀ v : S.V, S.height v ^ n * c ∈ S.O' v) :
    Budget S.O' (fun v => S.height v ^ n * c) where
  ne v := mul_ne_zero (pow_ne_zero _ (S.h_ne _)) hc
  integral := hm
  big x := by
    obtain ⟨m, d, -, hd, h⟩ := S.big (Set.finite_singleton x)
    refine ⟨m, d ^ n / c ^ m, div_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hc), fun v => ?_⟩
    rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hc),
      pow_right_comm (S.height v), ← mul_pow]
    have hy : S.height v ^ m * d ∈ S.O' v := (h v.val).1
    refine ⟨pow_mem hy _, ?_⟩
    rw [← Nat.succ_pred_eq_of_pos hn, pow_succ, mul_assoc]
    exact mul_mem (pow_mem hy _) ((h v.val).2 x rfl)

/-- Determinant of any distribution, with triangular frame changes. -/
lemma pseudo_distribution (cheap : FiltrationDeterminantBound) [Finite ι] [CharZero F]
    (hN : 0 < S.N) {r : ℕ} (D : Fin r → Derivation k F F) (hD : LinearIndependent F D)
    (E : S.V → Fin r → Derivation k F F)
    (hE : ∀ v i, S.Regular v.val (E v i))
    (b : S.V → Fin r → Fin r → F)
    (htri : ∀ v i j, j < i → b v i j = 0)
    (htrans : ∀ v j, E v j = ∑ i, b v i j • D i) :
    S.Pseudo (fun v => ∏ i, b v i i) := by
  obtain ⟨L, hL⟩ := S.barrier hN
  obtain ⟨n, c, hn, hc, h⟩ := S.big (Set.finite_range S.x)
  have budget := S.budget hn hc (fun v => (h v.val).1)
  intro k
  obtain ⟨m, hm, d, hd, h'⟩ := cheap S.O' _ budget (r + 1) L _
    (fun N _ => S.test hL D hD E hE b htri htrans _
      (fun v => (h v.val).2 _ (Set.mem_range_self _)) N)
    (k * n)
  refine ⟨n * m, c ^ m * d, Nat.mul_pos hn hm, mul_ne_zero (pow_ne_zero _ hc) hd, fun v => ?_⟩
  specialize h' v
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h'
  rw [pow_mul, Pi.mul_apply, mul_pow (S.height v), Pi.pow_apply, ← pow_mul,
    ← mul_assoc, ← mul_pow, mul_right_comm _ _ c]
  exact h'

/-- Use the excess in the slope inequality to clear any small budget.
We also exploit pseudo-effectivity of `f` itself, to handle d=0 uniformly. -/
lemma eff_of_slope {f : S.Cost} (hf : S.Pseudo f)
    (ht : S.Pseudo ((S.height ^ S.N)⁻¹ * f ^ S.d))
    (a : ℕ) (ha : S.d < S.N * a) :
    S.Eff (f ^ a / S.height) := by
  apply Eff.root (Nat.succ_pos (S.d * 2))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
    (show (S.d * 2 + 1) + 1 ≤ S.N * (a * 2) by rw [← mul_assoc]; omega)
  have he := ((S.eff_height.pseudo.pow r).mul
    ((ht.pow (a * 2)).mul (hf.pow a))) 1
  rw [pow_one] at he
  convert he using 1
  funext v
  have hn : S.height v ≠ 0 := S.h_ne _
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, Pi.div_apply]
  rw [mul_pow, inv_pow, ← pow_mul, hr, pow_add _ _ r, pow_succ _ (S.d * 2 + 1), div_pow]
  field_simp
  simp only [Nat.succ_eq_add_one]
  ring

end OAI.NumberTheory.Vojta.Geometry.Arc.Data
