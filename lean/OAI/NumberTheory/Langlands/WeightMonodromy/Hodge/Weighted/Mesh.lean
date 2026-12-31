module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Bin
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Slope

/-!
# Mesh adapted to an additive subgroup

Goal: pairs of integers lying on a line modulo a prime ideal
and also constrained by a subgroup `S`.

`R` is a common scale:
every pair (not necessarily in `S`) has a perturbation of size ≤2R
by elements of S in both coordinates, putting it on the line.
On the other hand, any pair of elements of S on the line with both sizes
≤R/64 is zero.

We specify a single common denominator `d` which can be canceled
in testing for membership of the line.

This file proves the main step choosing the line via a slope.
Auxiliary assumptions needed:

* reduction to a large finite field (avoiding d)
* spacing and bounded representatives at spatial scale N,
  with reduction injective on radius N
  and with the S-elements there sufficiently numerous (> √(2q)).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open NumberField

variable {E : Type} [Field E] [NumberField E]

structure Mesh (S : AddSubgroup (𝓞 E)) (d : ℕ) where
  R : ℝ
  pos : 0 < R
  line : 𝓞 E → 𝓞 E → Prop
  zero : line 0 0
  sub {x y x' y'} : line x y → line x' y' → line (x-x') (y-y')
  mul {x y} : line x y → ∀ a, line (a*x) (a*y)
  cancel {x y} : line (d*x) (d*y) → line x y
  short {x y} : x ∈ S → y ∈ S → line x y →
    house (x : E) ≤ R/64 → house (y : E) ≤ R/64 → x = 0 ∧ y = 0
  perturb (x y) : ∃ u ∈ S, ∃ v ∈ S, house (u : E) ≤ 2*R ∧
    house (v : E) ≤ 2*R ∧ line (x-u) (y-v)

namespace Mesh

open Finset

lemma house_sub (x y : 𝓞 E) : house (((x-y : 𝓞 E) : E)) ≤ house (x : E) + house (y : E) := by
  change house ((x:E)-y) ≤ _
  unfold house
  rw [map_sub]
  exact norm_sub_le ..

variable {S : AddSubgroup (𝓞 E)}
  {F : Type} [Fintype F] [Field F]
  (f : 𝓞 E →+* F)

open Classical in
/-- Residues represented in the r-ball of S. -/
def haveAt (S : AddSubgroup (𝓞 E)) (r : ℝ) : Finset F :=
  univ.filter fun z => ∃ x ∈ S, f x = z ∧ house (x : E) ≤ r

lemma haveAt_iff (r : ℝ) (z : F) :
    z ∈ haveAt f S r ↔ ∃ x ∈ S, f x = z ∧ house (x : E) ≤ r := by
  classical
  simp [haveAt]

lemma mono : Monotone (haveAt f S) := by
  intro r r' h z hz
  rw [haveAt_iff] at hz ⊢
  obtain ⟨x,hx,rfl,hx'⟩ := hz
  exact ⟨_,hx,rfl,hx'.trans h⟩

private lemma multiples [DecidableEq F] (a : F) (R : ℝ) (hR : 0 < R)
    (inj : Set.InjOn f {x | house (x : E) ≤ R})
    (hs : #{z ∈ haveAt f S (R/2) ×ˢ haveAt f S (R/2) |
      Slope.draw a z = 0} ≤ 27)
    (x y : 𝓞 E) (hx : x ∈ S) (hy : y ∈ S)
    (hl : f x + a * f y = 0)
    (hx' : house (x : E) ≤ R/64)
    (hy' : house (y : E) ≤ R/64) :
    x = 0 ∧ y = 0 := by
  -- Otherwise 32 distinct kernel pairs, contradicting 27.
  have size {z : 𝓞 E} (hz : house (z : E) ≤ R/64) {n : ℕ} (hn : n < 32) :
      house ((n • z : 𝓞 E) : E) ≤ R/2 := by
    change house (n • (z:E)) ≤ _
    rw [ nsmul_eq_mul, house_nat_mul]
    calc
      _ ≤ 32 * (R/64) := by
        gcongr
        · exact house_nonneg _
        · exact_mod_cast hn.le
      _ = _ := by ring
  let U := Finset.range 32
  let g (n : ℕ) := (f (n • x), f (n • y))
  have many : #(U.image g) ≤ 27 := by
    apply le_trans (card_le_card _) hs
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    have hn' := mem_range.mp hn
    apply mem_filter.mpr
    constructor
    · rw [mem_product, haveAt_iff, haveAt_iff]
      exact ⟨⟨_,S.nsmul_mem hx n,rfl,size hx' hn'⟩,
        ⟨_,S.nsmul_mem hy n,rfl,size hy' hn'⟩⟩
    · change f (n • x) + a * f (n • y) = 0
      rw [map_nsmul, map_nsmul, mul_smul_comm, ← smul_add, hl, smul_zero]
  have : ¬ Set.InjOn g U := fun h => by
    rw [card_image_iff.mpr h, card_range] at many
    omega
  simp only [Set.InjOn, not_forall] at this
  obtain ⟨n,hn,m,hm,e,hne⟩ := this
  have z0 {z : 𝓞 E} (hz : house (z : E) ≤ R/64)
      (ez : f (n • z) = f (m • z)) : z = 0 := by
    have e' := inj
      ((size hz (mem_range.mp hn)).trans (half_le_self hR.le))
      ((size hz (mem_range.mp hm)).trans (half_le_self hR.le)) ez
    by_contra nz
    simp only [nsmul_eq_mul] at e'
    exact hne (Nat.cast_injective (mul_right_cancel₀ nz e'))
  exact ⟨z0 hx' (congrArg Prod.fst e), z0 hy' (congrArg Prod.snd e)⟩

lemma at_scale {R : ℝ} (hR : 0 < R)
    (inj : Set.InjOn f {x | house (x : E) ≤ R})
    {d : ℕ} (hd : (d : F) ≠ 0)
    (small : #(haveAt f S (R/2))^2 ≤ 2 * Fintype.card F)
    (big : 2 * Fintype.card F ≤ #(haveAt f S R)^2) :
    ∃ m : Mesh S d, m.R = R := by
  classical
  have h : haveAt f S (R/2) ⊆ haveAt f S R := mono f (half_le_self hR.le)
  obtain ⟨a,onto,few⟩ := Slope.between _ (product_subset_product h h)
    (by rwa [card_product, ← sq]) (by rwa [card_product, ← sq])
  exact ⟨{
    R
    pos := hR
    line x y := f x + a * f y = 0
    zero := by simp
    sub := by
      intro x y x' y' h₁ h₂
      rw [map_sub, map_sub, mul_sub, sub_add_sub_comm, h₁,h₂,sub_zero]
    mul := by
      intro x y h z
      rw [map_mul,map_mul,mul_left_comm a, ← mul_add,h,mul_zero]
    cancel := by
      intro x y h
      rw [map_mul,map_mul,map_natCast,mul_left_comm a,← mul_add] at h
      exact (mul_eq_zero.mp h).resolve_left hd
    short := multiples f a R hR inj few _ _
    perturb := by
      intro x y
      obtain ⟨⟨i,j⟩, hij, ⟨k,l⟩, hkl, e⟩ := onto (f x + a * f y)
      simp only [mem_product, haveAt_iff] at hij hkl
      obtain ⟨⟨u,hu,rfl,bu⟩,⟨v,hv,rfl,bv⟩⟩ := hij
      obtain ⟨⟨u',hu',rfl,bu'⟩,⟨v',hv',rfl,bv'⟩⟩ := hkl
      refine ⟨_, S.sub_mem hu hu', _, S.sub_mem hv hv', ?_, ?_, ?_⟩
      · rw [two_mul]
        exact (house_sub ..).trans (add_le_add bu bu')
      · rw [two_mul]
        exact (house_sub ..).trans (add_le_add bv bv')
      · simp only [Slope.draw] at e
        simp only [map_sub]
        linear_combination - e
  },rfl⟩

private lemma cross {B N : ℝ} (hB : 0 < B)
    (k : ℝ → ℕ) (hk : Monotone k) (q : ℕ)
    (small : k B < q) (big : q ≤ k N) :
    ∃ R, B ≤ R ∧ R ≤ N ∧ k (R/2) ≤ q ∧ q ≤ k R := by
  classical
  have hBN : B < N := lt_of_not_ge fun h => (big.trans (hk h)).not_gt small
  have hN : 0 < N := hB.trans hBN
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (N/B) (show 1 < (2:ℝ) by norm_num)
  have hp (n : ℕ) : 0 < (2:ℝ)^n := by positivity
  have ex : ∃ n : ℕ, k (N/2^n) < q := by
    have h : N / 2^n < B := (div_lt_iff₀ (hp n)).mpr ((div_lt_iff₀' hB).mp hn)
    exact ⟨n, (hk h.le).trans_lt small⟩
  have small' := Nat.find_spec ex
  match h : Nat.find ex with
  | 0 => rw [h,pow_zero,div_one] at small'; exact (big.not_gt small').elim
  | n+1 =>
    have big' := (Nat.find_min ex (show n < Nat.find ex by omega))
    change ¬ k (N/2^n) < q at big'
    have qb := le_of_not_gt big'
    rw [h,pow_succ, ← div_div] at small'
    refine ⟨_, ?_, ?_, small'.le, qb⟩
    · exact le_of_not_ge fun he => (qb.trans (hk he)).not_gt small
    · exact div_le_self hN.le (one_le_pow₀ (by norm_num))

variable (E) in
def boxes (r : ℝ) := Nat.card (Bin.Codes (fun _ : E →+* ℂ => r))

private lemma uniform {x y : E} {r t : ℝ} (hr : 0 < r)
    (hx : house x ≤ r * t) (hy : house y ≤ r * t)
    (h : Bin.id (fun _ => t) r x = Bin.id (fun _ => t) r y) :
    house (x-y) ≤ r :=
  Bin.close hr
    (fun σ => (norm_embedding_le_house x σ).trans hx)
    (fun σ => (norm_embedding_le_house y σ).trans hy) h

private lemma upper (B : ℝ) :
    #(haveAt f S B) ≤ boxes E (2*B) := by
  let I := haveAt f S B
  choose x hx ex bx using fun i : I => (haveAt_iff f _ _).mp i.property
  have g : Function.Injective (fun i => Bin.id (fun _ => 2*B) (1/2) (x i : E)) := by
    intro i j h
    have b : house ((x i : E) - x j) ≤ 1/2 := by
      apply uniform (by norm_num) _ _ h
      · exact (bx i).trans (by linarith)
      · exact (bx j).trans (by linarith)
    have e : x i = x j := by
      apply Subtype.ext
      by_contra ne
      have := one_le_house_of_isIntegral ((x i).property.sub (x j).property)
        (sub_ne_zero.mpr ne)
      exact (not_le_of_gt (by norm_num : (1:ℝ)/2 < 1)) (this.trans b)
    exact Subtype.ext ((ex i).symm.trans ((congrArg f e).trans (ex j)))
  have k := Nat.card_le_card_of_injective _ g
  rw [Nat.card_eq_fintype_card (α := ↥I), Fintype.card_coe] at k
  exact k

private lemma lower {N : ℝ} (hN : 0 < N) {C : ℝ}
    (rep : ∀ z, ∃ x ∈ S, f x = z ∧ house (x : E) ≤ N * C) :
    Fintype.card F ≤ boxes E (C) * #(haveAt f S N) := by
  choose x hx ex bx using rep
  let b (i : F) := Bin.id (fun _ => C) N (x i : E)
  let j := Function.invFun b
  have hz (i : F) : i - j (b i) ∈ haveAt f S N := by
    rw [haveAt_iff]
    exact ⟨_, S.sub_mem (hx i) (hx (j (b i))), by rw [map_sub,ex,ex],
      uniform hN (bx _) (bx _) (Function.invFun_eq (f := b) ⟨_,rfl⟩).symm⟩
  have g : Function.Injective (fun i => (b i, (⟨_,hz i⟩ : ↥(haveAt f S N)))) := by
    intro i k h
    have e : b i = b k := congrArg Prod.fst h
    have z : i - j (b i) = k - j (b k) := congrArg (fun p => p.2.val) h
    rwa [e, sub_left_inj] at z
  have k := Nat.card_le_card_of_injective _ g
  rw [Nat.card_eq_fintype_card, Nat.card_prod,
    Nat.card_eq_fintype_card (α := ↥(haveAt f S N)), Fintype.card_coe] at k
  exact k

private lemma arithmetic {x y z : ℕ} (hz : 0 < z)
    (h : z ≤ x * y) (h' : 2*x^2 ≤ z) :
    2*z ≤ y^2 := by
  apply Nat.le_of_mul_le_mul_left _ hz
  calc
    z * (2*z) = 2*z^2 := by ring
    _ ≤ 2*(x*y)^2 := by gcongr
    _ = 2*x^2*y^2 := by ring
    _ ≤ z * y^2 := Nat.mul_le_mul_right _ h'

/-- A sufficiently large residue field suffices. -/
lemma large {B N : ℝ} (hB : 0 < B) (hN : 0 < N)
    {d : ℕ} (hd : (d : F) ≠ 0)
    {C : ℝ}
    (inj : Set.InjOn f {x | house (x : E) ≤ N})
    (rep : ∀ z, ∃ x ∈ S, f x = z ∧ house (x : E) ≤ N * C)
    (size : boxes E (2*B)^2 + 2 * boxes E C ^2 < Fintype.card F) :
    ∃ m : Mesh S d, B ≤ m.R := by
  obtain ⟨R,hR,hRN,sm,bg⟩ := cross hB
    (fun r => #(haveAt f S r)^2)
    (fun _ _ h => Nat.pow_le_pow_left (card_le_card (mono f h)) _)
    (2 * Fintype.card F)
    (lt_of_le_of_lt (Nat.pow_le_pow_left (upper f B) _) (by omega))
    (arithmetic Fintype.card_pos (lower f hN rep) (by omega))
  obtain ⟨m,hm⟩ := at_scale f (hB.trans_le hR) (inj.mono fun _ h => le_trans h hRN)
    hd sm bg
  exact ⟨m,hm.symm ▸ hR⟩

end Mesh
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
