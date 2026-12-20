module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Mesh
public import OAI.NumberTheory.RankCircuits.XL.Seed.Soft

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}
variable {x y : K}

def Grid (S : Finset Nat.Primes) (x : K) : Prop :=
  ∀ σ, Soft S 1 (mesh x σ)

namespace Grid

lemma zero : Grid S (0 : K) :=
  fun σ ↦ by simpa using Soft.zero (S := S) (K := ℚ) zero_le_one

lemma add (hx : Grid S x) (hy : Grid S y) : Grid S (x+y) :=
  fun σ ↦ by simpa using (hx σ).add (hy σ)

lemma neg (hx : Grid S x) : Grid S (-x) :=
  fun σ ↦ by simpa using (hx σ).neg

lemma deck (hx : Grid S x) (g : Deck K) : Grid S (g x) :=
  fun σ ↦ by rw [mesh_deck]; exact hx _

lemma nat (hx : Grid S x) (n : ℕ) : Grid S (x * n) :=
  fun σ ↦ by rw [← nsmul_eq_mul', map_nsmul, Pi.smul_apply,nsmul_eq_mul']; exact (hx σ).mul' (Soft.nat n)

lemma ceiling (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    ∃ c > 0, ∀ x : K, Grid S x → Soft S c x := by
  obtain ⟨c,hc,b⟩ := Soft.bound S (railBasis (K := K))
  refine ⟨c,hc,fun x hx ↦ ?_⟩
  rw [← mesh_sum x]
  exact Soft.sum hc.le fun σ _ ↦ by rw [Rat.smul_def,mul_comm]; exact (b σ).mul' (hx σ).cast

lemma floor (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) :
    ∃ c > 0, ∀ x : K, Soft S c x → Grid S x := by
  obtain ⟨c,hc,b⟩ := Soft.shrink S zero_lt_one ((railBasis (K := K)).traceDual)
  exact ⟨c,hc,fun _ hx σ ↦ by rw [mesh_trace]; exact (b hx σ).trace zero_le_one⟩

end Grid

def Lining (S : Finset Nat.Primes) (d : ℕ) (x : K) : Prop :=
  Grid S (x / d)

namespace Lining

variable {d e : ℕ}

lemma zero : Lining S d (0 : K) := by rw [Lining,zero_div]; exact Grid.zero
lemma add (hx : Lining S d x) (hy : Lining S d y) : Lining S d (x+y) := by
  rw [Lining,add_div]; exact Grid.add hx hy
lemma neg (hx : Lining S d x) : Lining S d (-x) := by
  rw [Lining,neg_div]; exact Grid.neg hx
lemma sub (hx : Lining S d x) (hy : Lining S d y) : Lining S d (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma deck (hx : Lining S d x) (g : Deck K) : Lining S d (g x) := by
  simpa [Lining] using Grid.deck hx g

lemma floor (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) (d : ℕ) :
    ∃ c > 0, ∀ x : K, Soft S c x → Lining S d x := by
  obtain ⟨b,hb,a⟩ := Grid.floor K S
  obtain ⟨c,hc,h⟩ := Soft.shrink S hb (fun _ : Unit ↦ (d : K)⁻¹)
  exact ⟨c,hc,fun _ hx ↦ a _ (by rw [div_eq_mul_inv]; exact h hx ())⟩

lemma lower (he : e ≠ 0) (hx : Lining S (d*e) x) : Lining S d x := by
  simpa [Lining, ← div_div,he] using Grid.nat hx e

lemma mesh_div (d : ℕ) (x : K) (σ : Arch K) :
    mesh (x / d) σ = mesh x σ / d := by
  simpa [Rat.smul_def,div_eq_inv_mul] using congrFun (mesh.map_smul (d : ℚ)⁻¹ x) σ

lemma fixed (Q : Subgroup (Deck K))
    (h : ∀ g ∈ Q, Lining S d (g x - x)) :
    ∃ y : K, Lining S d (y-x) ∧ ∀ g ∈ Q, g y = y := by
  let y := mesh.symm (fun σ ↦ mesh x (rails.base Q σ))
  refine ⟨y,fun σ ↦ ?_,fun g hg ↦ mesh.injective (funext fun σ ↦ ?_)⟩
  · obtain ⟨g,hg,e⟩ := rails.base_rel Q σ
    simpa only [mesh_div,y,map_sub,Pi.sub_apply,mesh_deck,inv_inv,e,LinearEquiv.apply_symm_apply] using h _ (Q.inv_mem hg) σ
  · simp [mesh_deck,y,rails.base_eq Q (Q.inv_mem hg)]

end Lining

structure Weft (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes)
    (c : ℝ) (d : ℕ) : Prop where
  touched : S.Nonempty
  pos : 0 < c
  lt : c < 1
  ne : d ≠ 0
  small {x : K} (Q : Subgroup (Deck K)) : Lining S d x → Soft S c (x / Nat.card Q)
  mul {x y : K} : Lining S d x → Soft S c y → Lining S d (x*y)

theorem weft_pair (K : Type) [Field K] [NumberField K] (hS : S.Nonempty)
    (p : Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ≤ ε, ∃ d, Weft K S c d ∧ Weft K S c (d*p.val) ∧
      ∀ x y : K, Lining S d x → Soft S c y → Lining S (d*p.val) (x*y) := by
  obtain ⟨m,hm,b⟩ := Grid.ceiling K S
  obtain ⟨r,hr,a⟩ := Lining.floor K S p.val
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (lt_min hε zero_lt_one) (div_pos hr hm))
  obtain ⟨⟨ce,cl⟩,cs⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hc'
  obtain ⟨u,hu,g⟩ := Soft.shrink S hc (fun Q : Subgroup (Deck K) ↦ (Nat.card Q : K)⁻¹)
  obtain ⟨d,hd,t⟩ := Soft.tiny_nat S (div_pos hu hm)
  have small {x : K} (Q : Subgroup (Deck K)) (hx : Lining S d x) :
      Soft S c (x / Nat.card Q) := by
    rw [div_eq_mul_inv]
    exact g (by simpa [mul_div_cancel₀ _ hm.ne',hd.ne'] using (b _ hx).mul t.cast) Q
  have mul {x y : K} (hx : Lining S d x) (hy : Soft S c y) :
      Lining S (d*p.val) (x*y) := by
    rw [Lining,Nat.cast_mul,← div_div, mul_div_right_comm]
    exact a _ (((b _ hx).mul hy).mono ((lt_div_iff₀' hm).mp cs).le)
  have hp := p.prop.ne_zero
  exact ⟨c,ce.le,d,
    ⟨hS,hc,cl,hd.ne',small, fun hx hy ↦ (mul hx hy).lower hp⟩,
    ⟨hS,hc,cl,mul_ne_zero hd.ne' hp,fun Q hx ↦ small Q (hx.lower hp),fun hx ↦ mul (hx.lower hp)⟩,
    fun _ _ ↦ mul⟩

namespace Weft

variable {c : ℝ} {d : ℕ} (w : Weft K S c d)
include w

lemma soft (hx : Lining S d x) : Soft S c x := by
  simpa using w.small ⊥ hx

lemma calm (hx : Lining S d (x-1)) : Calm S x :=
  (w.soft hx).calm w.lt

lemma soft_ne (hx : Soft S c (x-1)) : x ≠ 0 := (hx.calm w.lt).ne w.touched

lemma mul_one (hx : Lining S d x) (hy : Soft S c (y-1)) : Lining S d (x*y) := by
  simpa [mul_sub] using (w.mul hx hy).add hx

lemma div_one (hx : Lining S d x) (hy : Soft S c (y-1)) : Lining S d (x/y) := by
  rw [div_eq_mul_inv]
  exact w.mul_one hx (by simpa [sub_div,w.soft_ne hy] using (hy.div (hy.calm w.lt)).neg)

lemma ratio (hx : Lining S d (x-y)) (hy : Soft S c (y-1)) : Lining S d (x/y-1) := by
  simpa [sub_div,w.soft_ne hy] using w.div_one hx hy

lemma unit_mul (hx : Lining S d (x-1)) (hy : Lining S d (y-1)) : Lining S d (x*y-1) := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact (w.mul_one hx (w.soft hy)).add hy

lemma unit_inv (hx : Lining S d (x-1)) : Lining S d (x⁻¹-1) := by
  simpa using w.ratio (x := 1) (by simpa using hx.neg) (w.soft hx)

end Weft

end OAI.NumberTheory.RankCircuits.XL.Seed
