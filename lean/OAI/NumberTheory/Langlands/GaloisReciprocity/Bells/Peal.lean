module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Clang
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Billow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bells.Cost
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.Param.Unitary

/-! # Comparison at each frequency -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bells

open Probe

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

variable {I J' : Type} [Fintype I] [Fintype J']

structure Choir (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    (k : ℕ) (z : ℤ) (I : Type) [Fintype I] where
  P : I → Param (LocalWeil K)
  m : I → Multiset ℤ
  x : I → ℝ
  label i : Label (P i) (m i)
  dim i : 0 < (P i).dim
  fits i : ∀ a ∈ m i, z ≤ a ∧ a ≤ z+k
  nonneg i : 0 ≤ x i
  prob : ∑ i, x i = 1

/-- Unpackaged form of the frequency response. -/
def mean (P : I → Param (LocalWeil K)) (Q : J' → Param (LocalWeil K))
    (x : I → ℝ) (y : J' → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, (x i * y j) * T (P i * (Q j).dual) t

variable {k : ℕ} {z : ℤ}

namespace Choir

variable (s : Choir K k z I) (r : Choir K k z J')

def rate (i : I) : ℝ := s.x i / (s.P i).dim

def profile (a : ℤ) : ℝ := ∑ i, s.rate i * (s.m i).count a

def signature : ℝ := ∑ i, s.rate i * stamp (s.P i)

private def edge (z : ℤ) (a : Nodes k) : ℤ := z + a.val

private def score (a : Nodes k) : ℝ := s.profile (edge z a)

private lemma score_nonneg (a) : 0 ≤ s.score a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (s.nonneg _) (by positivity))
    (by positivity)

private lemma gather (f : ℤ → ℝ) :
    ∑ a, s.score a * f (edge z a) = ∑ i, s.rate i * tally (s.m i) f := by
  have he : Function.Injective (edge (k := k) z) := by
    intro a b hab; unfold edge at hab; exact Fin.ext (by omega)
  simp only [score, profile, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hm : ∀ a ∈ s.m i, a ∈ Set.range (edge (k := k) z) := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := s.fits i a ha
    exact ⟨⟨(a-z).toNat, by omega⟩, by simp [edge]; omega⟩
  rw [tally_eq_sum _ _ he hm, Finset.mul_sum]
  simp [mul_assoc]

private lemma score_sum : ∑ a, s.score a = 1 := by
  have h := s.gather (fun _ => 1)
  simp only [mul_one, tally_const, nsmul_eq_mul] at h
  rw [h, ← s.prob]
  apply Finset.sum_congr rfl
  intro i _
  rw [rate, (s.label i).card, div_mul_cancel₀]
  exact_mod_cast (s.dim i).ne'

private lemma gather_two (f : ℤ → ℤ → ℝ) :
    energy s.score r.score (fun a b => f (edge z a) (edge z b)) =
      ∑ i, ∑ j, (s.rate i * r.rate j) *
        tally (s.m i) (fun a => tally (r.m j) (f a)) := by
  rw [energy]
  simp_rw [r.gather]
  rw [s.gather (fun a => ∑ j, r.rate j * tally (r.m j) (f a))]
  simp [tally_sum, tally_mul_left, Finset.mul_sum, mul_assoc]

private lemma read_mean (t) :
    mean s.P r.P s.x r.x t =
      absDegree K / 2 * energy s.score r.score (wave t) -
      correction t * (s.signature * r.signature) := by
  let f := fun a b : ℤ => G |(a : ℝ) - b| t
  have : wave (k := k) t = (fun a b => f (edge z a) (edge z b)) := by
    ext; simp [wave, point, f, edge]
  rw [this, s.gather_two, signature, signature, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [T, (s.label i).fee_pair t (r.label j), rate, rate, Param.dim_mul, Param.dim_dual]
  unfold f
  push_cast
  ring

/-- Both bounds; at every real frequency (stronger also than infinity-frequency). -/
lemma compare (hs : s.signature = r.signature)
    {C : ℝ} (hc : C = J k ∨ C = H k ∧ s.profile = r.profile) (t : ℝ) :
    mean s.P r.P s.x r.x t ≤ absDegree K / 2 * (G 0 t + C) := by
  rw [read_mean, hs]
  apply le_trans (sub_le_self _ (mul_nonneg (Tools.correction_nonneg t)
    (mul_self_nonneg _)))
  gcongr
  apply wave_le _ _ s.score_nonneg r.score_nonneg s.score_sum r.score_sum
  exact hc.imp_right fun ⟨h,p⟩ => ⟨h,funext fun _ => congrFun p _⟩

end Choir

private lemma gentle_tally (m : Multiset ℂ) (h : ∀ μ ∈ m, 0 ≤ μ.re) :
    Gentle (fun t => tally m (fun μ => psi (μ + t * Complex.I))) := by
  induction m using Multiset.induction with
  | empty => simpa using gentle_const 0
  | cons μ m ih =>
    simp only [tally_cons]
    exact (Tools.gentle μ (h _ (by simp))).add (ih (fun x hx => h _ (by simp [hx])))

lemma gentle_T {P : Param (LocalWeil K)} (hp : P.Unitary) : Gentle (T P) :=
  (gentle_tally P.shifts (fun _ hm => hp.shifts_re_nonneg hm)).div_const _

lemma gentle_G_zero : Gentle (G 0) := by
  unfold G
  exact (Tools.gentle _ (by simp)).add (Tools.gentle _ (by simp))

lemma Choir.estimate (s : Choir K k z I) (r : Choir K k z J')
    (hs : s.signature = r.signature)
    {C : ℝ} (hc : C = J k ∨ C = H k ∧ s.profile = r.profile) :
    Estimate (fun t => absDegree K / 2 * (G 0 t + C)) (mean s.P r.P s.x r.x) where
  gentle := gentle_sum _ fun i => gentle_sum _ fun j =>
    (gentle_T ((s.label i).unit.mul (r.label j).unit.dual)).const_mul _
  upper := (gentle_G_zero.add (gentle_const C)).const_mul _
  bound := s.compare r hs hc

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bells
