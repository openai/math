module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Small
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.Module.ZMod
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Characters
import OAI.ArithmeticGeometry.Langlands.House.Coordinates
import OAI.ArithmeticGeometry.Langlands.Word.More
import OAI.ArithmeticGeometry.Langlands.Word.Card
import OAI.ArithmeticGeometry.Langlands.Packing

/-!
# Mask character from absence of collisions
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open NumberField

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem box (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (G : Type) [AddCommGroup G] [Finite G]
      (L : (ι → ℤ) →+ G) (Q : (ι → ℤ) →+ UnitAddCircle) (r : ι → ℝ) (P : ℝ),
      (∀ i, 1 ≤ r i) → 1 ≤ P →
      (∀ x, (∀ i, ‖(x i : ℤ)‖ ≤ C * (P * r i)) → L x = 0 → x = 0) →
      ∃ χ : G →+ UnitAddCircle, ∀ x, (∀ i, ‖(x i : ℤ)‖ ≤ r i) → ‖χ (L x) - Q x‖ ≤ 1 / P := by
  let D := (2 : ℝ) ^ Fintype.card ι
  let B := D * (Fintype.card ι + 1 : ℝ)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hD (by simp)
  refine ⟨4 * B, by linarith only [hB], ?_⟩
  intro G _ _ L Q r P rp hP inj
  let w i := B * (P * r i)
  have wp (i) : 1 ≤ w i := one_le_mul_of_one_le_of_one_le
    hB (one_le_mul_of_one_le_of_one_le hP (rp i))
  let N i := ⌈w i⌉₊
  have hp (i) : 0 < N i := Nat.ceil_pos.mpr (by linarith only [wp i])
  obtain ⟨χ, hχ⟩ := approximate_character L Q N hp <| by
    intro x hx
    apply inj
    intro i
    rw [Int.norm_eq_abs, mul_assoc]
    have h₁ : |(x i : ℝ)| < 2 * (N i : ℝ) := by exact_mod_cast hx i
    have h₂ : (N i : ℝ) < w i + 1 :=
      Nat.ceil_lt_add_one ((by norm_num : (0 : ℝ) ≤ 1).trans (wp _))
    change _ ≤ 4 * w i
    linarith only [h₁, h₂, wp i]
  refine ⟨χ, fun x hx => (hχ x).trans ?_⟩
  simp only [Int.norm_eq_abs] at hx
  have hp' : 0 < B * P := mul_pos (by linarith only [hB]) (by positivity)
  have hterm (i) : |(x i : ℝ)| / N i ≤ 1 / (B * P) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hp i) hp', one_mul]
    refine (mul_le_mul_of_nonneg_right (hx i) hp'.le).trans ?_
    rw [show r i * (B * P) = w i by unfold w; ring]
    exact Nat.le_ceil _
  change D * _ ≤ _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hterm i)) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have h : D * Fintype.card ι ≤ B := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one) (by positivity)
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp' (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Given box radii R, S and inverse tolerance P, injectivity is required
through C·P times larger radii. -/
theorem separate (c : Codec E K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (z : Word K n) (R S P den num : ℝ),
      1 ≤ R → 1 ≤ S → 1 ≤ P →
      C * (P * R) ≤ Real.exp den → C * (P * S) ≤ Real.exp num →
      Real.exp num < c.base ^ n → ¬Collision c z den num →
      ∀ Q : 𝓞 E →+ UnitAddCircle, ∃ χ : Word K n →+ UnitAddCircle,
        ∀ d e : 𝓞 E, house (d : E) ≤ R → house (e : E) ≤ S →
          ‖χ (z * c.red n d + c.red n e) - Q d‖ ≤ 1 / P := by
  classical
  obtain ⟨A, hA, ha⟩ := House.coordinate_bounds E
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let b : (𝓞 E) ≃ₗ[ℤ] (ι → ℤ) := (RingOfIntegers.basis E).equivFun
  obtain ⟨B, hB, hbox⟩ := box (Sum ι ι)
  let C := A * (B * A)
  refine ⟨C, one_le_mul_of_one_le_of_one_le hA
    (one_le_mul_of_one_le_of_one_le hB hA), ?_⟩
  intro n z R S P den num hR hS hP hr hs hb hno Q
  let X := Sum ι ι → ℤ
  let parse (f : ι → Sum ι ι) : X →+ 𝓞 E :=
    { toFun := fun x => b.symm (x ∘ f)
      map_zero' := b.symm.map_zero
      map_add' := fun x y => b.symm.map_add (x ∘ f) (y ∘ f) }
  let d := parse Sum.inl
  let e := parse Sum.inr
  let L : X →+ Word K n :=
    { toFun := fun x => z * c.red n (d x) + c.red n (e x)
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, mul_add]; abel }
  let r := Sum.elim (fun _ : ι => R) (fun _ : ι => S)
  have rp (i) : 1 ≤ r i := by cases i; exact hR; exact hS
  obtain ⟨χ, hχ⟩ := hbox _ L (Q.comp d) (fun i => A * r i) P
      (fun i => one_le_mul_of_one_le_of_one_le hA (rp i)) hP <| by
    intro x hx hz
    have aux (f : ι → Sum ι ι) (s : ℝ) (s1 : 1 ≤ s) (hf : ∀ j, r (f j) = s) :
        house (parse f x : E) ≤ C * (P * s) := by
      apply (ha (parse f x)).2.trans
      change A * ‖b (b.symm (x ∘ f))‖ ≤ _
      rw [b.apply_symm_apply, show C * (P * s) = A * (B * (P * (A * s))) by
        unfold C; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Function.comp_apply, ← hf j]
      exact hx (f j)
    have hd : house (d x : E) ≤ Real.exp den := (aux _ R hR (fun _ => rfl)).trans hr
    have he : house (e x : E) ≤ Real.exp num := (aux _ S hS (fun _ => rfl)).trans hs
    change z * c.red n (d x) + c.red n (e x) = 0 at hz
    have dz : d x = 0 := by
      by_contra hn
      apply hno
      refine ⟨d x, -e x, hn, hd, ?_, ?_⟩
      · simpa [House.house_neg] using he
      · rw [map_neg]
        exact eq_neg_of_add_eq_zero_left hz
    rw [dz, map_zero, mul_zero, zero_add] at hz
    have ez : e x = 0 := by
      by_contra hn
      exact hb.not_ge ((c.spacing hz hn).trans he)
    have xd : x ∘ Sum.inl = 0 := b.symm.injective (dz.trans b.symm.map_zero.symm)
    have xe : x ∘ Sum.inr = 0 := b.symm.injective (ez.trans b.symm.map_zero.symm)
    funext i
    cases i with
    | inl i => exact congrFun xd i
    | inr i => exact congrFun xe i
  refine ⟨χ, fun a v ha₁ hv => ?_⟩
  let x := Sum.elim (b a) (b v)
  have dx : d x = a := b.symm_apply_apply _
  have ex : e x = v := b.symm_apply_apply _
  rw [← dx, ← ex]
  refine hχ x ?_
  intro i
  cases i with
  | inl i => exact (norm_le_pi_norm (b a) i).trans ((ha a).1.trans
      (mul_le_mul_of_nonneg_left ha₁ (by positivity)))
  | inr i => exact (norm_le_pi_norm (b v) i).trans ((ha v).1.trans
      (mul_le_mul_of_nonneg_left hv (by positivity)))

local notation "ℓ" => (resChar K : ℕ)
local notation "I" => Fin (absDegree K)

private theorem nilpotent {A M : Type} [AddCommGroup A] [AddCommGroup M]
    (f : A →+ M) (p n : ℕ) (sur : ∀ x, ∃ a y, x - f a = p • y)
    (nil : ∀ x : M, (p ^ n) • x = 0) : Function.Surjective f := by
  intro x
  have aux k : ∃ a y, x - f a = (p ^ k) • y := by
    induction k with
    | zero => exact ⟨0, x, by simp⟩
    | succ k ih =>
      obtain ⟨a, y, h⟩ := ih
      obtain ⟨b, z, g⟩ := sur y
      refine ⟨a + (p ^ k) • b, z, ?_⟩
      rw [map_add, map_nsmul, ← sub_sub, h, ← smul_sub, g, pow_succ, mul_smul]
  obtain ⟨a, y, h⟩ := aux n
  exact ⟨a, (sub_eq_zero.mp (h.trans (nil y))).symm⟩

private theorem basis_aux (p d : ℕ) [Fact (Nat.Prime p)]
    (M : Type) [AddCommGroup M] [Module (ZMod p) M] [Fintype M]
    (card : Fintype.card M = p ^ d) :
    ∃ b : Fin d → M, ∀ x, ∃ c : Fin d → ℤ, (∑ i, c i • b i) = x := by
  have rk : Module.finrank (ZMod p) M = d := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := M)
    rw [card, ZMod.card] at h
    exact (pow_right_strictMono₀ (Fact.out : Nat.Prime p).one_lt).injective h.symm
  have : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod p) M rk
  refine ⟨b, fun x => ?_⟩
  choose c hc using fun i => ZMod.intCast_surjective (b.repr x i)
  exact ⟨c, by simp_rw [← Int.cast_smul_eq_zsmul (ZMod p), hc]; exact b.sum_repr x⟩

private theorem basis_one :
    ∃ b : I → Word K 1, ∀ x, ∃ c : I → ℤ, (∑ i, c i • b i) = x := by
  have : Fact (Nat.Prime ℓ) := ⟨(resChar K).prop⟩
  let : Module (ZMod ℓ) (Word K 1) := AddCommGroup.zmodModule (fun x => by
    rw [nsmul_eq_mul, show (ℓ:Word K 1) = 0 by simpa using (@Word.pow_eq_zero K _ _ _ 1),
      zero_mul])
  exact basis_aux ℓ _ _ (by rw [Word.card, one_mul])

private theorem coordinates (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((I → ZMod (ℓ^n)) ≃+ Word K n) := by
  have : NeZero (ℓ^n) := ⟨pow_ne_zero _ (resChar K).prop.ne_zero⟩
  have nil (x : Word K n) : (ℓ ^ n) • x = 0 := by
    rw [nsmul_eq_mul, Nat.cast_pow, Word.pow_eq_zero, zero_mul]
  let := AddCommGroup.zmodModule nil
  obtain ⟨b, hb⟩ := basis_one (K := K)
  choose v hv using fun i => Word.reduce_surjective hn (b i)
  let f : (I → ZMod (ℓ^n)) →+ Word K n := {
    toFun := fun x => ∑ i, x i • v i
    map_zero' := by simp
    map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
  }
  refine ⟨AddEquiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨nilpotent f ℓ n ?_ nil, by simp [Word.card, pow_mul]⟩)⟩
  intro x
  obtain ⟨c, hc⟩ := hb (Word.reduce hn x)
  have r : Word.reduce hn (x - f (fun i => c i)) = 0 := by
    simpa [f, sub_eq_zero, Int.cast_smul_eq_zsmul, hv] using hc.symm
  rw [Word.reduce_eq_zero, pow_one] at r
  obtain ⟨y, hy⟩ := r
  exact ⟨_, y, by rw [hy, nsmul_eq_mul]⟩

theorem mask_target {k b : ℕ} (lt : k < b) (p : ℕ) [NeZero p]
    (hp : p = ℓ ^ (b-k)) :
    ∃ Q : I → Word K b →+ UnitAddCircle,
      ∀ z : I → ZMod p, ∃ x, ∀ i, Q i (ℓ ^ k * x) = (z i).toAddCircle := by
  subst p
  obtain ⟨e⟩ := coordinates (K := K) (b-k) (by omega)
  have h := Nat.sub_le b k
  choose Q hQ using fun i => exact_character ((Word.incl h).toAddMonoidHom.comp e.toAddMonoidHom)
    (ZMod.toAddCircle.comp (Pi.evalAddMonoidHom (fun _ : I => ZMod (ℓ^(b-k))) i))
    ((Word.incl_injective h).comp e.injective)
  refine ⟨Q, fun z => ?_⟩
  obtain ⟨x, hx⟩ := Word.reduce_surjective h (e z)
  have xi := Word.incl_reduce h x
  rw [show b-(b-k)=k by omega, hx] at xi
  refine ⟨x, fun i => ?_⟩
  rw [← xi]
  exact hQ i z

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
