module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Silk.Petal
public import OAI.AlgebraicGeometry.Langlands.Affinoid.Crisp

/-!
# The probing projective map
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


variable (K r)

structure Canvas (n : ℕ) where
  paint : Vec r (MvPolynomial (Fin r) K)
  size : r < n
  crisp (i) : Crisp (n-r-1) (paint i)

variable {K r} {n : ℕ}

namespace Canvas

open ArithmeticGeometry.Langlands
open MvPolynomial
variable (F : Canvas K r n)

include F in
lemma pos : 0 < n := (Nat.zero_le r).trans_lt F.size

def chordUnit (K r) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] : (T K r)ˣ :=
  (show IsUnit (∏ i : Fin r, rim K i) by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | insert _ _ hi ih => rw [Finset.prod_insert hi]; exact (rim_unit _).mul ih).unit

def tap (i : Fin r) : T K r :=
  (rim K i ^ n - 1) * (↑((chordUnit K r)⁻¹)) + plug K (Fin r) (F.paint i)

lemma tap_taut (i) : Taut (F.tap i) := by
  apply Taut.add _ (F.crisp i).taut
  apply Taut.mul
  · exact Taut.sub (fun x => by simp [hoop_norm]) (fun _ => by simp)
  intro x
  have u : ‖x (chordUnit K r)‖ = 1 := by
    change ‖x (∏ i : Fin r, rim K i)‖ = _
    simp [hoop_norm]
  rw [← one_mul (‖x _‖), ← u, ← norm_mul, ← map_mul]
  simp [u]

variable {A : Type} [CommRing A] [Algebra K A]
  {B : Type} [CommRing B] [Algebra K B]

/-- The map equations, cleared of denominators. -/
def Shows (x y : Vec r A) : Prop :=
  ∀ i, x i ^ n = 1 + (∏ k, x k) * (y i - aeval x (F.paint i))

variable {F}
lemma Shows.map {x y : Vec r A} (h : F.Shows x y) (f : A →ₐ[K] B) :
    F.Shows (f ∘ x) (f ∘ y) := by
  have e : f.comp (aeval x) = aeval (f ∘ x) := by ext; simp
  intro i
  simp only [Function.comp_apply, ← e, AlgHom.comp_apply]
  rw [← map_pow, h]
  simp

lemma Shows.unique {x y z : Vec r A} (h : F.Shows x y) (g : F.Shows x z)
    (u : IsUnit (∏ k, x k)) : y = z := by
  funext i
  exact sub_left_inj.mp (u.mul_right_inj.mp (add_right_inj _ |>.mp ((h i).symm.trans (g i))))

variable (F)
lemma shows_tap : F.Shows (rim K) F.tap := by
  intro i
  unfold tap plug
  rw [add_sub_cancel_right]
  let u := chordUnit K r
  change _ = 1 + u.val * (_ * (u⁻¹).val)
  rw [mul_left_comm]
  simp

lemma shows_exists (x : Vec r A) (u : IsUnit (∏ k, x k)) :
    ∃ y, F.Shows x y := by
  refine ⟨fun i => (x i ^ n - 1) * ↑(u.unit⁻¹) + aeval x (F.paint i), fun i => ?_⟩
  rw [add_sub_cancel_right, mul_left_comm, u.mul_val_inv, mul_one, add_sub_cancel]

variable {F}
lemma show_bound {x y : Vec r K} (h : F.Shows x y) (s : ℝ) (hs : 1 ≤ s)
    (hy : ∀ i, ‖y i‖ ≤ s ^ (n-r)) (i) :
    ‖x i‖ ≤ s := by
  by_contra! t
  obtain ⟨j,-,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖x i‖)
    ⟨i, Finset.mem_univ i⟩
  let v := ‖x j‖
  have hx (k) : ‖x k‖ ≤ v := hj _ (Finset.mem_univ k)
  have tv : s < v := t.trans_le (hx i)
  have v1 := hs.trans_lt tv
  have v0 := zero_lt_one.trans v1
  have sub : 0 < n-r := Nat.sub_pos_of_lt F.size
  have lt : ‖y j - aeval x (F.paint j)‖ < v ^ (n-r) := NA.sub_lt
    ((hy j).trans_lt (pow_lt_pow_left₀ tv (zero_le_one.trans hs) sub.ne'))
    ((blow (F.crisp j).short (F.crisp j).coeff _ v v1.le hx).trans_lt
      (pow_lt_pow_right₀ v1 (by omega)))
  have prod : ‖∏ i, x i‖ ≤ v ^ r := by
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg _) (fun i _ => hx i)
  have : ‖x j ^ n‖ < v ^ n := by
    rw [h]
    apply NA.add_lt
    · rw [norm_one]
      exact one_lt_pow₀ v1 F.pos.ne'
    · rw [norm_mul, show v ^ n = v ^ r * v ^ (n-r) by rw [← pow_add]; congr 1; omega]
      exact (mul_le_mul_of_nonneg_right prod (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left lt (by positivity))
  rw [norm_pow] at this
  exact lt_irrefl _ this

lemma show_low {x y : Vec r K} (h : F.Shows x y) (s : ℝ) (hs : 1 ≤ s)
    (hy : ∀ i, ‖y i‖ ≤ s ^ (n-r)) (i) :
    1 ≤ ‖x i‖ * s ^ n := by
  have s0 := zero_lt_one.trans_le hs
  by_contra! t
  have xi : ‖x i‖ < 1 :=
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hs)).trans_lt t
  have hx := show_bound h s hs hy
  have prod : ‖∏ j, x j‖ ≤ ‖x i‖ * s ^ r := by
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hx j)).trans ?_
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    exact pow_le_pow_right₀ hs (Nat.sub_le ..)
  have bound : ‖y i - aeval x (F.paint i)‖ ≤ s ^ (n-r) :=
    NA.sub_le (hy i) ((blow (F.crisp i).short (F.crisp i).coeff _ _ hs hx).trans
      (pow_le_pow_right₀ hs (Nat.sub_le ..)))
  have : ‖(1 : K)‖ < 1 := by
    rw [eq_sub_iff_add_eq.mpr (h i).symm]
    apply NA.sub_lt
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) xi F.pos.ne'
    rw [norm_mul]
    refine (mul_le_mul prod bound (norm_nonneg _) (by positivity)).trans_lt ?_
    rwa [mul_assoc, ← pow_add, Nat.add_sub_of_le F.size.le]
  simp at this

lemma Shows.spin {x y : Vec r K} (h : F.Shows x y) (hy : InDisk y) : Spin x := by
  have hy' : ∀ i, ‖y i‖ ≤ 1 ^ (n-r) := fun i => by simpa using hy i
  exact fun i => le_antisymm (show_bound h 1 le_rfl hy' i)
    (by simpa using show_low h 1 le_rfl hy' i)

lemma Shows.disk {x y : Vec r K} (h : F.Shows x y) (hx : Spin x) : InDisk y := by
  obtain ⟨z,hz⟩ := hoop_pt hx
  have g := (F.shows_tap).map z
  rw [show z ∘ rim K = x by exact funext hz] at g
  rw [h.unique g (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hx.ne i)))]
  exact fun i => F.tap_taut i z

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Canvas
