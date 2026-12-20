module

public import OAI.NumberTheory.RankCircuits.XL.GK.Arc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold
open UpperHalfPlane
open Real (pi)
open Metric

open scoped LaurentSeries PowerSeries
open PowerSeries hiding X
open LaurentSeries (HasSumAt Represents)

def Glow (N : ℕ) (g : ℂ⟦X⟧) (A : ℝ) : Prop :=
  ∃ f : ℍ → ℂ, (∀ τ, HasSumAt (g:ℂ⸨X⸩) (q N τ) (f τ)) ∧
    (∀ τ, f (skew N • τ) = f τ) ∧
    (∀ τ : ℍ, τ.im = 1/N^5 → ‖f τ‖ ≤ Real.exp A)

variable {N : ℕ} {g h : ℂ⟦X⟧} {A B : ℝ}

lemma Glow.mono (h : Glow N g A) (h' : A ≤ B) : Glow N g B :=
  let ⟨f,hf,hi,hb⟩ := h
  ⟨f,hf,hi,fun τ ht => (hb τ ht).trans (Real.exp_le_exp.mpr h')⟩

lemma Glow.mul (hg : Glow N g A) (hh : Glow N h B) :
    Glow N (g*h) (A+B) := by
  obtain ⟨f,hf,hi,hb⟩ := hg
  obtain ⟨v,hv,hi',hb'⟩ := hh
  refine ⟨fun τ => f τ * v τ, ?_, fun τ => by simp only [hi,hi'], ?_⟩
  · intro τ
    rw [coe_mul]
    exact (hf τ).mul (hv τ) (q_ne _ _)
  · intro τ ht
    rw [norm_mul,Real.exp_add]
    gcongr
    · exact hb τ ht
    · exact hb' τ ht

lemma Glow.pow (hg : Glow N g A) (n : ℕ) : Glow N (g^n) (n*A) := by
  obtain ⟨f,hf,hi,hb⟩ := hg
  refine ⟨fun τ => f τ ^ n, ?_, fun τ => by simp only [hi], ?_⟩
  · intro τ
    rw [coe_pow]
    exact (hf τ).pow (q_ne _ _) n
  · intro τ ht
    rw [norm_pow,Real.exp_nat_mul]
    gcongr
    exact hb τ ht

lemma Glow.intCast {c : ℤ} (hc : |(c:ℝ)| ≤ Real.exp A) : Glow N c A := by
  refine ⟨fun _ => c, ?_,fun _ => rfl, fun _ _ => by simpa⟩
  intro τ
  rw [map_intCast,← map_intCast (HahnSeries.C (Γ:=ℤ) (R:=ℂ))]
  exact .C _

lemma Glow.sum {ι : Type*} [Fintype ι] {x : ι → ℂ⟦X⟧}
    (hx : ∀ i, Glow N (x i) A) (hc : Fintype.card ι ≤ Real.exp B) :
    Glow N (∑ i, x i) (B+A) := by
  choose f hf hi hb using hx
  refine ⟨fun τ => ∑ i, f i τ, ?_, fun _ => Finset.sum_congr rfl (fun _ _ => hi _ _), ?_⟩
  · intro τ
    rw [map_sum]
    exact HasSumAt.sum _ fun i _ => hf i τ
  · intro τ ht
    refine (norm_sum_le_of_le _ (fun i _ => hb i τ ht)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add]
    gcongr

variable [NeZero N] {f : ℍ → ℂ}

private lemma disk (hf : ∀ τ, HasSumAt (g:ℂ⸨X⸩) (q N τ) (f τ)) :
    Represents (g:ℂ⸨X⸩) 1 (LaurentSeries.sumAt g) := by
  intro z hz hw
  obtain ⟨τ,rfl⟩ := pre_q (N:=N) hz hw
  rw [(hf τ).sumAt]; exact hf τ

lemma glow_exists (hf : ∀ τ, HasSumAt (g:ℂ⸨X⸩) (q N τ) (f τ))
    (hi : ∀ τ, f (skew N • τ) = f τ) : ∃ A, Glow N g A := by
  obtain ⟨B,hb⟩ := (isCompact_sphere (0:ℂ) (circleR N)).exists_bound_of_continuousOn
    ((disk hf).differentiableOn.continuousOn.mono (fun z hz => by
      obtain ⟨τ,rfl,_⟩ := pre_q_circle (sphere_arc hz)
      exact q_mem N τ))
  refine ⟨B,f,hf,hi,?_⟩
  intro τ ht
  rw [← (hf τ).sumAt]
  exact (hb (q N τ) (by simpa using (circleR_eq τ).mpr ht)).trans
    (by linarith [Real.add_one_le_exp B])

lemma Glow.gain (hn : (10:ℝ) ≤ N) (h : Glow N g A)
    {m : ℕ} (hm : coeff m g ≠ 0) (hz : ∀ i < m, coeff i g = 0) :
    ‖coeff m g‖ ≤ Real.exp (A-m/N^4) := by
  have him : (g:ℂ⸨X⸩).coeff m ≠ 0 := by rwa [LaurentSeries.coeff_coe_powerSeries]
  have ord : (g:ℂ⸨X⸩).order = m := by
    refine (HahnSeries.order_le_of_coeff_ne_zero him).antisymm
      ((LaurentSeries.hasOrder_iff_of_ne_zero (fun e => him (by simp [e]))).mp
        (LaurentSeries.hasOrder_iff.mpr ?_))
    intro i hi
    by_cases h : i < 0
    · exact (LaurentSeries.hasOrder_coe g).coeff_eq_zero h
    lift i to ℕ using le_of_not_gt h
    rw [LaurentSeries.coeff_coe_powerSeries,hz i (by exact_mod_cast hi)]
  obtain ⟨f,hf,hi,hb⟩ := h
  obtain ⟨v,hv,e,he⟩ := (disk hf).normal
  rw [ord,LaurentSeries.coeff_coe_powerSeries] at he
  rw [← he]
  refine circle_gain hn hv.differentiableOn ?_ hi hb
  intro τ
  rw [← (hf τ).sumAt,e (q_mem N τ),ord]
  simp only [zpow_natCast]

end OAI.NumberTheory.RankCircuits.XL.GK
