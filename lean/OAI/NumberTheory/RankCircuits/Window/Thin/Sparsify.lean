module

public import Mathlib.Algebra.Field.ZMod
public import OAI.NumberTheory.RankCircuits.Window.Thin.Offset

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter Real
open scoped Topology


namespace Thin

open Finset

section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma card_affine (s : Finset K) {x y : K} (h : x ≠ y) :
    #{g : K × K | g.1 ≠ 0 ∧ g.1*x + g.2 ∈ s ∧ g.1*y + g.2 ∈ s} = #s.offDiag := by
  apply card_bij (fun g _ => (g.1*x + g.2, g.1*y + g.2))
  · intro g hg
    obtain ⟨h0,hx,hy⟩ := (mem_filter.mp hg).2
    exact mem_offDiag.mpr ⟨hx, hy, fun he =>
      h (mul_left_cancel₀ h0 (add_right_cancel he))⟩
  · intro g _ k _ he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    have h₁ : g.1 = k.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      linear_combination hx - hy
    rw [h₁] at hx
    exact Prod.ext h₁ (add_left_cancel hx)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp huv
    let a := (u-v)/(x-y)
    have ha : a*(x-y) = u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have hx : a*x + (u-a*x) = u := by ring
    have hy : a*y + (u-a*x) = v := by linear_combination -ha
    refine ⟨(a,u-a*x), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, Prod.ext hx hy⟩
    · exact div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr h)
    · simpa only [hx] using hu
    · simpa only [hy] using hv

end

variable {p : ℕ}

private abbrev Keep (s : Finset (ZMod p)) (g : Pattern → ZMod p × ZMod p) (x : ℝ) : Prop :=
  ∀ f, (g f).1 ≠ 0 ∧ (g f).1 * hash p f x + (g f).2 ∈ s

private lemma card_keep [Fact p.Prime] (s : Finset (ZMod p)) {x y : ℝ}
    (h : ∀ f, hash p f x ≠ hash p f y) :
    #{g | Keep s g x ∧ Keep s g y} = #s.offDiag ^ Fintype.card Pattern := by
  have heq : ({g | Keep s g x ∧ Keep s g y} : Finset _) =
      Fintype.piFinset fun f =>
        {a : ZMod p × ZMod p | a.1 ≠ 0 ∧ a.1 * hash p f x + a.2 ∈ s ∧ a.1 * hash p f y + a.2 ∈ s} := by
    ext
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h f => ⟨(h.1 f).1,(h.1 f).2,(h.2 f).2⟩,
      fun h => ⟨fun f => ⟨(h f).1,(h f).2.1⟩, fun f => ⟨(h f).1,(h f).2.2⟩⟩⟩
  rw [heq, Fintype.card_piFinset]
  simp_rw [fun f => card_affine s (h f), prod_const, card_univ]

universe u
variable {ι : Type u}

private lemma keep_separated [Fact p.Prime] {s : Finset (ZMod p)} (hs : Avoid s)
    (g : Pattern → ZMod p × ZMod p)
    {t : Finset ι} {x : ι → ℝ} (ht : Spaced t x)
    (hx : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ f, hash p f (x i) ≠ hash p f (x j)) :
    Separated (t.filter (fun i => Keep s g (x i))) x := by
  refine ⟨ht.subset (filter_subset ..), ?_⟩
  intro i hi j hj k hk hne a b ha hb hab
  by_contra! h
  obtain ⟨f,hf⟩ := hash_detect p ha hb hab h
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  obtain ⟨-, hk'⟩ := mem_filter.mp hk
  apply hx i hi j hj hne f
  apply mul_left_cancel₀ (hi' f).1
  have he := hs _ (hi' f).2 _ (hj' f).2 _ (hk' f).2 a b ha hb hab
  exact add_right_cancel (he (by linear_combination (g f).1 * hf))

private lemma thin_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → ι → Prop) [∀ w i, Decidable (P w i)]
    (t : Finset ι) (F : ι × ι → ℝ) (n : ℕ) {X D : ℝ}
    (hc : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → #{w | P w i ∧ P w j} = n)
    (hn : (Fintype.card Ω : ℝ) ≤ n * X)
    (hD : 0 ≤ D)
    (h : ∀ w, ∑ ij ∈ (t.filter (P w)).offDiag, F ij ≤ D) :
    ∑ ij ∈ t.offDiag, F ij ≤ X * D := by
  have he (w) : (t.filter (P w)).offDiag =
      t.offDiag.filter (fun ij => P w ij.1 ∧ P w ij.2) := by
    ext
    simp only [mem_offDiag, mem_filter]
    tauto
  have hn' : n ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero, zero_mul] at hn
    exact (not_lt.mpr hn) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  calc
    _ = ∑ w, ∑ ij ∈ (t.filter (P w)).offDiag, F ij := by
      simp_rw [he, sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl ?_
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
      rw [← sum_filter, sum_const, hc i hi j hj hne, nsmul_eq_mul]
    _ ≤ ∑ _w : Ω, D := sum_le_sum fun w _ => h w
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      gcongr

/-- Upgrade an upper bound on pair sums over all separated sublayouts. -/
theorem sparsify (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {ι : Type u} (t : Finset ι) (x : ι → ℝ) (F : ι × ι → ℝ) (D : ℝ),
      0 ≤ D → (∀ i ∈ t, x i ∈ Set.Icc 0 (X^A)) → Spaced t x →
      (∀ s ⊆ t, Separated s x → ∑ ij ∈ s.offDiag, F ij ≤ D) →
      ∑ ij ∈ t.offDiag, F ij ≤ X * D := by
  filter_upwards [eventually_ge_atTop 64, behrend (A+1) (Fintype.card Pattern)] with X hX hb
  obtain ⟨p,s,L,hp,hp',hs,_,hL,hc⟩ := hb
  have hp'' : 8*X^A + 56 < p := by
    have h₁ := one_le_pow₀ (n := A) (show 1 ≤ X by linarith)
    rw [pow_succ] at hp'
    linarith [mul_le_mul_of_nonneg_left hX (zero_le_one.trans h₁)]
  let : Fact p.Prime := ⟨hp⟩
  intro I t x F D hD hx ht h
  have hxy (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hne : i ≠ j) (f) :=
    hash_ne hp'' f (hx i hi) (hx j hj) (ht i hi j hj hne)
  refine thin_sum (fun g i => Keep s g (x i)) t F (#s.offDiag ^ Fintype.card Pattern)
    (fun i hi j hj hne => card_keep s (hxy i hi j hj hne)) ?_ hD
    (fun g => h _ (filter_subset ..) (keep_separated hs g ht hxy))
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Nat.cast_pow, Nat.cast_mul,
    ← sq, Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) hc _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hL (pow_nonneg (Nat.cast_nonneg _) _)

end Thin

end OAI.NumberTheory.RankCircuits.Window
