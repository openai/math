module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Basin

/-! # Energy bound at a given frequency -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe

variable {k : ℕ}

def energy (x y : Nodes k → ℝ) (A : Nodes k → Nodes k → ℝ) :=
  ∑ i, x i * ∑ j, y j * A i j

variable (x y : Nodes k → ℝ)

private lemma sub (z : Nodes k → ℝ) :
    energy (x-y) z R = energy x z R - energy y z R := by
  simp [energy, sub_mul, Finset.sum_sub_distrib]

private lemma comm : energy x y R = energy y x R := by
  simp only [energy, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, R_comm]

private lemma const (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1) (c) :
    energy x y (fun _ _ => c) = c := by simp [energy, ← Finset.sum_mul, hx, hy]

lemma energy_add (A B) :
    energy x y (A+B) = energy x y A + energy x y B := by
  simp [energy, mul_add, Finset.sum_add_distrib]

lemma energy_mono (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    {A B} (h : ∀ i j, A i j ≤ B i j) : energy x y A ≤ energy x y B :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (hy j)) (hx i)

private lemma energy_mass (hx : ∑ i, x i = 1) :
    energy x mass R = H k := by
  simp [energy, (equilibrium k).node, ← Finset.sum_mul, hx]

lemma max_energy (hx : ∑ i, x i = 1) : energy x x R ≤ H k := by
  obtain rfl | hn := eq_or_ne x mass
  · exact (energy_mass _ hx).le
  have h : energy (x-mass) (x-mass) R < 0 :=
    neg (by simp [Finset.sum_sub_distrib, hx, mass_sum]) (sub_ne_zero.mpr hn)
  rw [sub, comm x, sub, comm mass (x-mass), sub, comm mass x,
    energy_mass _ hx, energy_mass _ (mass_sum k)] at h
  linarith

private lemma entry_le (i j : Nodes k) : R i j ≤ J k := by
  apply Tools.strictMono.monotoneOn (Set.mem_Ici.mpr (abs_nonneg _))
    (Set.mem_Ici.mpr (by positivity))
  have h (i : Nodes k) : 0 ≤ point i ∧ point i ≤ k := by
    unfold point
    exact ⟨by positivity, by exact_mod_cast (show i.val ≤ k by omega)⟩
  exact abs_le.mpr ⟨by linarith [h i,h j], by linarith [h i,h j]⟩

def wave (t : ℝ) (i j : Nodes k) := G |point i - point j| t

lemma wave_le
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx' : ∑ i, x i = 1) (hy' : ∑ i, y i = 1)
    {C : ℝ} (hc : C = J k ∨ C = H k ∧ x=y)
    (t : ℝ) : energy x y (wave t) ≤ G 0 t + C := by
  suffices energy x y R ≤ C by
    rw [← const x y hx' hy' (G 0 t)]
    apply le_trans _ (add_le_add le_rfl this)
    rw [← energy_add]
    exact energy_mono x y hx hy fun _ _ => Tools.bound (abs_nonneg _) _
  rcases hc with rfl | ⟨rfl,rfl⟩
  · rw [← const x y hx' hy' (J k)]
    exact energy_mono x y hx hy entry_le
  · exact max_energy x hx'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
