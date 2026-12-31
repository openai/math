module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Redundancy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.ReadCost
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Option

/-!
# Frame geometry

* Recoding in frame coordinates: discretize an invertible matrix
  as a genuine permutation. The trick is to do this immediately
  on a doubled alphabet, then apply Hall's theorem.
* Near a coordinate direction we align by a small shear.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Matrix Finset

private theorem cancel_factor {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (e : Equiv.Perm (α × β)) :
    ∃ d : Equiv.Perm α, ∀ x, ∃ y, (e (x,y)).1 = d x := by
  classical
  let t (x : α) := univ.image (fun y => (e (x,y)).1)
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp (by
    intro s
    have hs : (s ×ˢ univ).image e ⊆ (s.biUnion t) ×ˢ univ := by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_biUnion.mpr
        ⟨x,(mem_product.mp hxy).1,mem_image.mpr ⟨y,mem_univ _,rfl⟩⟩,mem_univ _⟩
    have h := card_le_card hs
    rw [card_image_of_injective _ e.injective, card_product, card_product, card_univ] at h
    exact le_of_mul_le_mul_right h Fintype.card_pos)

  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), fun x => ?_⟩
  obtain ⟨y,-,hy⟩ := mem_image.mp (h x)
  exact ⟨y,hy⟩

theorem double {G : Type} [AddCommGroup G] [Fintype G] (f g : G → G) :
    ∃ d : Equiv.Perm G, ∀ x, ∃ y, f (x + g y) - y = d x :=
  cancel_factor (β := G) {
    toFun := fun (x,y) => (f (x + g y) - y, x + g y)
    invFun := fun (z,t) => (t - g (f t - z), f t - z)
    left_inv := by rintro ⟨_,_⟩; simp
    right_inv := by rintro ⟨_,_⟩; simp
  }

variable {r n b : ℕ} {Ω : Type}

abbrev Dir (r : ℕ) := Axis r → ℝ
abbrev Mat (r : ℕ) := Matrix (Axis r) (Axis r) ℝ

lemma axis_card (r : ℕ) : Fintype.card (Axis r) ≤ r+16 := by simp [Axis]

def axes : Tier r n ≃ Payload r n where
  toFun x i := Option.elim i x.1 x.2
  invFun y := (y none,fun j => y (some j))
  left_inv _ := rfl
  right_inv _ := by ext i; cases i <;> rfl

def liftVec (x : Payload r n) : Dir r := fun i => (x i).toReal

def disc (M : Mat r) (x : Payload r n) : Payload r n :=
  fun i => Digit.floor n ((M *ᵥ liftVec x) i)



structure Frame (r n b : ℕ) where
  R : Rate r
  log_le : Real.log b ≤ R.J
  length_le : (n:ℝ) / Real.sqrt b ≤ R.J
  M : Mat r
  N : Mat r
  MN : M * N = 1
  NM : N * M = 1
  boundM : ∀ i j, |M i j| ≤ R.size 0
  boundN : ∀ i j, |N i j| ≤ R.size 0

namespace Frame

variable (F : Frame r n b)

def coord (x : Tier r n) : Dir r := F.M *ᵥ liftVec (axes x)

lemma back (x : Tier r n) : F.N *ᵥ F.coord x = liftVec (axes x) := by
  rw [coord,mulVec_mulVec,F.NM,one_mulVec]

def recode : Tier r n ≃ Payload r n :=
  axes.trans (double (disc F.M) (disc F.N)).choose

lemma recode_spec (x : Tier r n) :
    ∃ y, disc F.M (axes x + disc F.N y) - y = F.recode x :=
  (double (disc F.M) (disc F.N)).choose_spec (axes x)

section
variable [HAPI] (p : FinLaw Ω)

lemma close_disc {M : Mat r} (hM : ∀ i j, |M i j| ≤ F.R.size 0)
    (X : Ω → Payload r n) (i) :
    Close F.R p (Digit.N n) 4 (fun x => liftVec (disc M (X x)) i)
      (fun x => (M *ᵥ liftVec (X x)) i) :=
  close_digit_floor F.R p n (k := 2) fun _ =>
    F.R.abs_dot (axis_card r) (hM i) (fun _ => F.R.abs_digit _)


lemma close_recode (X : Ω → Tier r n) (i) :
    Close F.R p (Digit.N n) 10 (fun x => liftVec (F.recode (X x)) i)
      (fun x => F.coord (X x) i) := by
  choose Y h using fun x => F.recode_spec (X x)
  let T x := axes (X x) + disc F.N (Y x)
  let Z x := liftVec (axes (X x)) + F.N *ᵥ liftVec (Y x)
  have hT j : Close F.R p (Digit.N n) 6 (fun x => liftVec (T x) j) (fun x => Z x j) :=
    (close_digit_add F.R p _ (fun x => axes (X x) j) _).trans
      ((Close.refl F.R p _ _).add (F.close_disc p F.boundN Y j))
  have hZ : Close F.R p (Digit.N n) 9 (fun x => liftVec (disc F.M (T x)) i)
      (fun x => (F.M *ᵥ Z x) i) :=
    (F.close_disc p F.boundM T i).trans
      (Close.dot (axis_card r) (F.boundM i) (X := fun x => liftVec (T x)) (Y := Z) hT)
  simp_rw [← h]
  refine (close_digit_sub F.R p _ (fun x => disc F.M (T x) i) (fun x => Y x i)).trans
    (hZ.also ?_)
  intro x
  unfold Z coord
  rw [mulVec_add,mulVec_mulVec,F.MN,one_mulVec,Pi.add_apply]
  unfold liftVec
  ring
end
end Frame


def Shear.land {p : Axis r → Prop} [DecidablePred p] (s : Shear b p) (x : Dir r) : Dir r :=
  fun i => if p i then x i + (s.mat *ᵥ x) i else 0

namespace Near

variable {i : Axis r} {d : Dir r}

lemma ratio (h : Near b i d) (j) (hj : j ≠ i) : |d j / d i| * b ≤ 1 := by
  rw [abs_div, div_mul_eq_mul_div, div_le_one (abs_pos.mpr h.1)]
  exact h.2 j hj

def lo (h : Near b i d) : Shear b (· ≠ i) where
  mat := of fun j k => if j ≠ i ∧ k = i then -(d j / d i) else 0
  support := by
    intro j k
    rw [of_apply]
    split
    · rename_i hjk
      exact fun _ => ⟨hjk.1, not_not_intro hjk.2⟩
    · simp
  bound j k := by
    rw [of_apply]
    split
    · rename_i hjk
      simpa using h.ratio j hjk.1
    · simp

def hi (h : Near b i d) : Shear b (· = i) where
  mat := of fun j k => if j = i ∧ k ≠ i then d k / d i else 0
  support := by
    intro j k
    rw [of_apply]
    split
    · rename_i hjk; exact fun _ => hjk
    · simp
  bound j k := by
    rw [of_apply]
    split
    · rename_i hjk; exact h.ratio k hjk.2
    · simp


lemma land_lo (h : Near b i d) (x : Dir r) :
    h.lo.land x = x - (x i / d i) • d := by
  funext j
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Shear.land]
  split
  · rename_i hj
    simp only [lo, mulVec,dotProduct,of_apply,eq_true hj,true_and]
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    ring
  · rename_i hj
    rw [not_ne_iff.mp hj, div_mul_cancel₀ _ h.1, sub_self]

lemma land_hi (h : Near b i d) (x : Dir r) :
    d i * h.hi.land x i = d ⬝ᵥ x := by
  rw [Shear.land, ite_eq_left rfl, mul_add]
  simp only [hi,mulVec,dotProduct,of_apply,true_and,mul_sum]
  rw [← add_sum_erase _ _ (mem_univ i)]
  simp only [ne_eq,not_true_eq_false,ite_false,zero_mul,mul_zero,zero_add]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ i)]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_left (mem_erase.mp hj).1, ← mul_assoc, mul_div_cancel₀ _ h.1]

end Near


namespace Frame

variable (F : Frame r n b) {i : Axis r} {A : Fin r → ℝ}

def loRead (A : Fin r → ℝ) (j : Fin r) (y : Dir r) : ℝ :=
  (F.N *ᵥ y) (some j) - A j * (F.N *ᵥ y) none

lemma loRead_spec (h : Near b i (F.M *ᵥ aug A)) (j) (x : Tier r n) :
    F.loRead A j (h.lo.land (F.coord x)) =
      (x.2 j).toReal - A j * x.1.toReal := by
  rw [loRead,h.land_lo,mulVec_sub,mulVec_smul,F.back,mulVec_mulVec,F.NM,one_mulVec]
  generalize F.coord x i / (F.M *ᵥ aug A) i = t
  change (x.2 j).toReal - t * (A j) - A j * (x.1.toReal - t * 1) = _
  ring

def hiRead (A : Fin r → ℝ) (i : Axis r) (y : Dir r) : ℝ :=
  ((aug A) ᵥ* F.N) i * y i

lemma hiRead_spec (h : Near b i ((aug A) ᵥ* F.N)) (x : Tier r n) :
    F.hiRead A i (h.hi.land (F.coord x)) =
      x.1.toReal + A ⬝ᵥ fun j => (x.2 j).toReal := by
  rw [hiRead,h.land_hi,← dotProduct_mulVec,F.back,dotProduct,Fintype.sum_option]
  rw [show aug A none = 1 from rfl,one_mul]
  rfl


variable [HAPI] {p : FinLaw Ω} {X : Ω → Tier r n} {Y : Ω → Dir r}

lemma close_loRead (h : Near b i (F.M *ᵥ aug A)) (hA : ∀ j, |A j| ≤ F.R.size 0)
    (hY : ∀ l, Close F.R p (Digit.N n) 30 (fun x => h.lo.land (F.coord (X x)) l)
      (fun x => Y x l)) (j) :
    Close F.R p (Digit.N n) 35 (fun x => (lowTier A (X x) j).toReal)
      (fun x => F.loRead A j (Y x)) := by
  have step (l) := Close.dot (axis_card r) (F.boundN l)
    (X := fun x => h.lo.land (F.coord (X x))) (Y := Y) hY
  apply (close_lowTier F.R p hA X j).trans (j := 34)
  simp_rw [← F.loRead_spec h]
  exact (step (some j)).sub ((step none).mul (hA j))

lemma close_hiRead (h : Near b i ((aug A) ᵥ* F.N)) (hA : ∀ j, |A j| ≤ F.R.size 0)
    (hY : ∀ l, Close F.R p (Digit.N n) 30 (fun x => h.hi.land (F.coord (X x)) l)
      (fun x => Y x l)) :
    Close F.R p (Digit.N n) 35 (fun x => (highTier A (X x)).toReal)
      (fun x => F.hiRead A i (Y x)) := by
  have h' (l) : |aug A l| ≤ F.R.size 0 := by
    cases l with
    | some j => exact hA j
    | none => simpa [aug] using F.R.size_one 0

  apply (close_highTier F.R p hA X).trans (j := 34)
  simp_rw [← F.hiRead_spec h]
  exact ((hY i).mul (F.R.abs_dot (axis_card r) h' (fun l => F.boundN l i))).up (by decide)

end Frame
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
