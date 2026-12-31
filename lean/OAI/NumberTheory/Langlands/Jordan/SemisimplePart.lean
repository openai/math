module

public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# Semisimple part of a linear operator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End Algebra

/-- Semisimple part, characterized below for finite dimension and perfect base field. -/
def ss (A : End k V) : End k V :=
  Classical.epsilon fun S => S.IsSemisimple ∧ IsNilpotent (A - S) ∧ S ∈ adjoin k {A}

variable [FiniteDimensional k V] [PerfectField k]
  {A B : End k V}

theorem ss_spec (A : End k V) :
    (ss A).IsSemisimple ∧ IsNilpotent (A - ss A) ∧ ss A ∈ adjoin k {A} := by
  suffices ∃ S : End k V, S.IsSemisimple ∧ IsNilpotent (A - S) ∧ S ∈ adjoin k {A} from
    Classical.epsilon_spec this
  obtain ⟨n, -, s, hs, hn, hss, rfl⟩ := A.exists_isNilpotent_isSemisimple
  exact ⟨s, hss, by simpa using hn, hs⟩

theorem semisimple_ss (A : End k V) : (ss A).IsSemisimple := (ss_spec A).1

theorem nilpotent_sub (A : End k V) : IsNilpotent (A - ss A) := (ss_spec A).2.1

theorem ss_mem (A : End k V) : ss A ∈ adjoin k {A} := (ss_spec A).2.2


theorem commute_ss (h : Commute A B) : Commute A (ss B) :=
  commute_of_mem_adjoin_singleton_of_commute (ss_mem B) h

theorem commute_ss_self (A : End k V) : Commute A (ss A) :=
  commute_ss (.refl _)

theorem commute_ss_ss (h : Commute A B) : Commute (ss A) (ss B) :=
  commute_ss (commute_ss h.symm).symm

/-- Characterization of the semisimple part. -/
theorem ss_eq (hc : Commute A B) (hs : B.IsSemisimple) (hn : IsNilpotent (A - B)) :
    ss A = B :=
  (isNilpotent_isSemisimple_unique (nilpotent_sub A) (semisimple_ss A) hn hs
    ((commute_ss_self A).sub_left (.refl _)) (hc.sub_left (.refl _)) (by simp)).2

theorem ss_eq_self : ss A = A ↔ A.IsSemisimple :=
  ⟨fun h => h ▸ semisimple_ss A, fun h => ss_eq (.refl _) h (by simp)⟩

@[simp] theorem ss_ss (A : End k V) : ss (ss A) = ss A :=
  ss_eq_self.mpr (semisimple_ss A)

theorem ss_eq_zero : ss A = 0 ↔ IsNilpotent A := by
  constructor
  · intro h; simpa only [h, sub_zero] using nilpotent_sub A
  · intro h; exact ss_eq (.zero_right _) isSemisimple_zero (by rwa [sub_zero])

theorem ss_eq_one : ss A = 1 ↔ IsNilpotent (A - 1) := by
  constructor
  · intro h; simpa only [h] using nilpotent_sub A
  · exact ss_eq (.one_right _) isSemisimple_id

@[simp] theorem ss_zero : ss (0 : End k V) = 0 := ss_eq_self.mpr isSemisimple_zero

@[simp] theorem ss_one : ss (1 : End k V) = 1 := ss_eq_self.mpr isSemisimple_id

theorem ss_add (h : Commute A B) : ss (A + B) = ss A + ss B := by
  apply ss_eq
  · exact ((commute_ss_self A).add_right (commute_ss h)).add_left
      ((commute_ss h.symm).add_right (commute_ss_self B))
  · exact (semisimple_ss A).add_of_commute (commute_ss_ss h) (semisimple_ss B)
  · rw [show A + B - (ss A + ss B) = (A - ss A) + (B - ss B) by abel]
    exact ((h.sub_right (commute_ss h)).sub_left
      ((commute_ss h.symm).symm.sub_right (commute_ss_ss h))).isNilpotent_add
      (nilpotent_sub A) (nilpotent_sub B)

@[simp] theorem ss_smul (x : k) (A : End k V) : ss (x • A) = x • ss A := by
  apply ss_eq (((commute_ss_self _).smul_left _).smul_right _)
      (IsSemisimple_smul _ (semisimple_ss A))
  rw [← smul_sub]
  obtain ⟨n, hn⟩ := nilpotent_sub A
  exact ⟨n, by rw [smul_pow, hn, smul_zero]⟩

theorem ss_mul (h : Commute A B) : ss (A * B) = ss A * ss B := by
  have h1 := commute_ss_self A
  have h2 := commute_ss_self B
  have h3 := commute_ss h
  have h4 := commute_ss h.symm
  have h5 := commute_ss_ss h
  apply ss_eq
  · exact (h1.mul_right h3).mul_left (h4.mul_right h2)
  · exact (semisimple_ss A).mul_of_commute h5 (semisimple_ss B)
  · rw [show A * B - ss A * ss B = A * (B - ss B) + (A - ss A) * ss B by
      rw [mul_sub, sub_mul]; abel]
    refine Commute.isNilpotent_add ?_
      ((h.sub_right h3).isNilpotent_mul_left (nilpotent_sub B))
      ((h3.sub_left h5).isNilpotent_mul_right (nilpotent_sub A))
    exact ((Commute.refl A).sub_right h1 |>.mul_right h3).mul_left
      (((h.symm.sub_right h4).sub_left (h3.symm.sub_right h5.symm)).mul_right
        (h2.sub_left (.refl _)))

@[simp] theorem ss_pow (A : End k V) (n : ℕ) : ss (A ^ n) = ss A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ss_mul ((Commute.refl A).pow_left n), ih, pow_succ]

end OAI.NumberTheory.Langlands.Jordan

/-!
## Naturality of semisimple parts
-/

namespace OAI.NumberTheory.Langlands.Jordan

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open Module End Algebra Function Polynomial

variable {W : Type*} [AddCommGroup W] [Module k W] {A : End k V} {B : End k W}

section Map
variable (f : V →ₗ[k] W) (hf : Semiconj f A B)
include hf


theorem semiconj_aeval (p : k[X]) : Semiconj f (aeval A p) (aeval B p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    intro v
    rw [aeval_C, aeval_C, algebraMap_end_apply, algebraMap_end_apply, map_smul]
  | add p q hp hq =>
    intro v
    rw [map_add, map_add (aeval B), LinearMap.add_apply, map_add, hp, hq,
      LinearMap.add_apply]
  | monomial n a ih =>
    intro v
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval B), aeval_X, aeval_X,
      mul_apply, ih, hf, mul_apply]

theorem aeval_eq_zero_of_surjective (hs : Surjective f) (p : k[X])
    (h : aeval A p = 0) : aeval B p = 0 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hs w
  rw [← semiconj_aeval f hf, h, LinearMap.zero_apply, map_zero]
  rfl

theorem semisimple_of_surjective [FiniteDimensional k V]
    (hs : Surjective f) (h : A.IsSemisimple) : B.IsSemisimple :=
  isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
    (aeval_eq_zero_of_surjective f hf hs _ (minpoly.aeval ..))

theorem semisimple_of_injective [FiniteDimensional k W]
    (hi : Injective f) (h : B.IsSemisimple) : A.IsSemisimple :=
  isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
    (LinearMap.ext fun v => hi (by rw [semiconj_aeval f hf, minpoly.aeval]; simp))

theorem ss_eq_aeval_of_surjective [FiniteDimensional k V] [FiniteDimensional k W]
    [PerfectField k] (hs : Surjective f) (p : k[X]) (hp : ss A = aeval A p) :
    ss B = aeval B p := by
  apply ss_eq
  · exact commute_of_mem_adjoin_singleton_of_commute (R := k)
      (by rw [adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)
      (Commute.refl B)
  · exact semisimple_of_surjective f (semiconj_aeval f hf p) hs (hp ▸ semisimple_ss A)
  · obtain ⟨n, hn⟩ := nilpotent_sub A
    rw [hp] at hn
    use n
    have hn' := aeval_eq_zero_of_surjective f hf hs ((X - p) ^ n) (by simpa)
    rwa [map_pow, map_sub, aeval_X] at hn'

end Map

variable [PerfectField k] [FiniteDimensional k V] [FiniteDimensional k W]

theorem exists_aeval_ss (A : End k V) : ∃ p : k[X], ss A = aeval A p := by
  have h := ss_mem A
  rw [adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p, hp⟩ := h
  exact ⟨p, hp.symm⟩

theorem ss_common (A : End k V) (B : End k W) :
    ∃ p : k[X], ss A = aeval A p ∧ ss B = aeval B p := by
  obtain ⟨p, hp⟩ := exists_aeval_ss (LinearMap.prodMap A B)
  exact ⟨p, ss_eq_aeval_of_surjective (LinearMap.fst k V W) (fun _ => rfl)
    (fun v => ⟨(v, 0), rfl⟩) p hp,
    ss_eq_aeval_of_surjective (LinearMap.snd k V W) (fun _ => rfl)
    (fun w => ⟨(0, w), rfl⟩) p hp⟩

theorem semiconj_ss (f : V →ₗ[k] W) (hf : Semiconj f A B) :
    Semiconj f (ss A) (ss B) := by
  obtain ⟨p, hA, hB⟩ := ss_common A B
  rw [hA, hB]
  exact semiconj_aeval f hf p

theorem ss_algHom (φ : End k V →ₐ[k] End k W) (A : End k V) :
    ss (φ A) = φ (ss A) := by
  obtain ⟨p, hA, hB⟩ := ss_common A (φ A)
  rw [hA, hB, aeval_algHom_apply]

theorem ss_prodMap (A : End k V) (B : End k W) :
    ss (LinearMap.prodMap A B) = LinearMap.prodMap (ss A) (ss B) := by
  have hf : Semiconj (LinearMap.fst k V W) (LinearMap.prodMap A B) A := fun _ => rfl
  have hs : Semiconj (LinearMap.snd k V W) (LinearMap.prodMap A B) B := fun _ => rfl
  exact LinearMap.ext fun z => Prod.ext (semiconj_ss _ hf z) (semiconj_ss _ hs z)

theorem ss_piMap {ι : Type*} [Finite ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module k (U i)] [∀ i, FiniteDimensional k (U i)] (f : ∀ i, End k (U i)) :
    ss (LinearMap.piMap f) = LinearMap.piMap (fun i => ss (f i)) := by
  apply LinearMap.ext
  intro z
  funext i
  have hp : Semiconj (LinearMap.proj i) (LinearMap.piMap f) (f i) := fun _ => rfl
  exact semiconj_ss _ hp z


theorem ss_tensor (A : End k V) (B : End k W) :
    ss (TensorProduct.map A B) = TensorProduct.map (ss A) (ss B) := by
  let F := TensorProduct.map A (1 : End k W)
  let G := TensorProduct.map (1 : End k V) B
  have hfg : F * G = TensorProduct.map A B := by
    unfold F G; rw [← TensorProduct.map_mul, mul_one, one_mul]
  have hgf : G * F = TensorProduct.map A B := by
    unfold F G; rw [← TensorProduct.map_mul, mul_one, one_mul]
  have hf (w : W) : Semiconj ((TensorProduct.mk k V W).flip w) A F := by
    intro v; simp [F]
  have hg (v : V) : Semiconj (TensorProduct.mk k V W v) B G := by
    intro w; simp [G]
  rw [← hfg, ss_mul (show Commute F G from hfg.trans hgf.symm)]
  apply LinearMap.ext
  intro z
  induction z with
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | tmul v w =>
    rw [mul_apply, TensorProduct.map_tmul]
    change ss F (ss G (TensorProduct.mk k V W v w)) = _
    rw [← semiconj_ss _ (hg v)]
    exact (semiconj_ss _ (hf (ss B w)) v).symm

omit [PerfectField k] [FiniteDimensional k V] in
theorem aeval_dual (A : End k V) (p : k[X]) :
    aeval (A.dualMap : End k (Dual k V)) p = (aeval A p).dualMap := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    ext z v
    change ((algebraMap k (End k (Dual k V))) a) z v = z ((algebraMap k (End k V)) a v)
    rw [algebraMap_end_apply, algebraMap_end_apply, map_smul]; rfl
  | add p q hp hq =>
    rw [map_add, hp, hq, map_add]
    ext z v
    exact (map_add z _ _).symm
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, ih, aeval_X]
    conv_rhs => rw [mul_comm, map_mul, aeval_X]
    rfl

theorem ss_dual (A : End k V) : ss A.dualMap = (ss A).dualMap := by
  obtain ⟨p, hA, hB⟩ := ss_common A A.dualMap
  rw [hA, hB, aeval_dual]

end OAI.NumberTheory.Langlands.Jordan
