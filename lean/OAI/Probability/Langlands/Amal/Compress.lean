module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.Transverse.Finite
public import OAI.Probability.Langlands.Amal.CleanWord
public import OAI.Probability.Langlands.Amal.Clean
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelBipro
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Two-sided compression
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal

open scoped Ac

namespace Compression

open Transverse

/-- Helper: measured-category specialization of simultaneous projection. -/
structure Estimates {C : Ac.{0}} [Tensor C] (r : C → ℝ) : Prop where
  output {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    (j : TFun C D) (hj : ∀ X, len D (j X) = r X) {X Y W Z : C}
    (hW : r W = 1) (f : Mor Y X) {g : Mor (X ⊗ₒ W) Z} {y ε : ℝ}
    (hg : Projects r g y ε) (hf : (len D).rk (j.map f) ≤ y) :
    (len D).rk (j.map f) - ε ≤ (len D).rk (j.map (f ▷ₐ W ≫ₐ g))
  input {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    (j : TFun C D) (hj : ∀ X, len D (j X) = r X) {X Y W Z : C}
    (hW : r W = 1) (f : Mor X Y) {g : Mor (X ⊗ₒ W) Z} {y ε : ℝ}
    (hg : Projects r g y ε) (hf : r X - (len D).rk (j.map f) ≤ y) :
    (len D).sb ((j.map (f ▷ₐ W)).ker ⊓ (j.map g).ker) ≤ ε

private theorem params {u δ : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hδ : 0 < δ) :
    ∃ k m : ℕ, 0 < k + m ∧ u ≤ k / (k + m : ℕ) ∧
      max (1-u - m / (k + m : ℕ)) 0 + noise (k + m) (1-u) ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2/δ) ((2/δ)^2))
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hn
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn₁
  let k := ⌈u * n⌉₊
  have hk : k ≤ n := Nat.ceil_le.mpr ((mul_le_mul_of_nonneg_right hu' hn'.le).trans_eq
    (one_mul _))
  refine ⟨k,n-k,?_⟩
  rw [Nat.add_sub_of_le hk]
  refine ⟨by exact_mod_cast hn', (le_div_iff₀ hn').mpr (Nat.le_ceil _), ?_⟩
  rw [← add_halves δ]
  apply add_le_add
  · refine max_le ?_ (by positivity)
    rw [Nat.cast_sub hk, sub_le_comm, le_div_iff₀ hn']
    have h : (k : ℝ) < u * n + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_lt_iff₀ hδ] at hn₁
    linarith
  · apply (noise_le ..).trans
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hs : 2/δ < Real.sqrt n := (Real.lt_sqrt (by positivity)).mpr hn₂
    rw [div_lt_iff₀ hδ] at hs
    linarith

variable {C : Ac.{0}} [Tensor C] [QLinear C]

open bipro in
private theorem complement (X N : C) (k m : ℕ) :
    let Y := bipro (fun _ : Fin k => cell X N (k+m))
    let W := X ⊗ₒ battery X N (k+m)
    ∃ (i : Mor Y W) (p : Mor W Y), i ≫ₐ p = aid Y ∧
      i ≫ₐ readout X N (Fin.natAdd k : Fin m → Fin (k+m)) = 0 := by
  let e := scatter X N (k+m)
  let Z := cell X N (k+m)
  let a : Mor (bipro (fun _ : Fin k => Z)) (bipro (fun _ : Fin (k+m) => Z)) :=
    desc (fun j => incl (fun _ : Fin (k+m) => Z) (Fin.castAdd m j))
  refine ⟨a ≫ₐ e.inv, e.hom ≫ₐ lift (fun j => proj (fun _ : Fin (k+m) => Z) (Fin.castAdd m j)), ?_, ?_⟩
  · rw [Mor.seq_assoc, e.inv_hom_seq]
    apply ext_in; intro j; apply ext_out; intro i
    simp [a]
    by_cases h : i = j
    · subst i; simp [Z]
    · rw [incl_proj_ne _ (Fin.castAdd_injective k m |>.ne h), incl_proj_ne _ h]
  · rw [readout, Mor.seq_assoc, e.inv_hom_seq]
    apply ext_in; intro j; apply ext_out; intro i
    simp [a]
    apply incl_proj_ne
    exact ne_of_lt (by simp [Fin.lt_def]; omega)

variable {r : C → ℝ}

private theorem input [FiniteAPI] (hr : Weighting r) (he : Estimates r)
    (allSizes : ∀ t : ℝ, 0 ≤ t → ∃ Y, r Y = t)
    (X : C) (hx : r X = 1) (f : Mor X X)
    {u δ : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hδ : 0 < δ) :
    ∃ (B Y : C) (i : Mor Y (X ⊗ₒ B)), r B = 1 ∧ u ≤ r Y ∧
      ∀ {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
        (j : TFun C D) (_ : ∀ X, len D (j X) = r X),
        u ≤ (len D).rk (j.map f) →
        r Y - δ ≤ (len D).rk (j.map (i ≫ₐ f ▷ₐ B)) := by
  obtain ⟨k,m,hn,hk,hm⟩ := params hu hu' hδ
  obtain ⟨N,hN⟩ := allSizes (k+m:ℕ)⁻¹ (by positivity)
  let B := battery X N (k+m)
  let Y := bipro (fun _ : Fin k => cell X N (k+m))
  let g := readout X N (Fin.natAdd k : Fin m → Fin (k+m))
  obtain ⟨i,p,ip,ig⟩ := complement X N k m
  have hb : r B = 1 := by
    unfold B
    rw [hr.battery_mass, hx, hN, one_pow, mul_one, mul_inv_cancel₀ (by positivity)]
  have hy : u ≤ r Y := by
    unfold Y
    rw [hr.output_mass X N hn, hb, hx, Fintype.card_fin, mul_one, one_mul]
    exact hk
  refine ⟨B,Y,i,hb,hy, ?_⟩
  intro D _ _ _ _ j hj hf
  let f' := f ▷ₐ B
  have loss : (len D).sb ((j.map f').ker ⊓ (j.map g).ker) ≤ δ := by
    have hg := FiniteAPI.projection hr X N hn (Fin.natAdd_injective m k)
      (sub_nonneg.mpr hu') (sub_le_self _ hu.le)
    rw [hx, mul_one, one_mul, Fintype.card_fin] at hg
    exact (he.input j hj hb f hg (by rw [hx]; exact sub_le_sub_left hf _)).trans hm
  have hi : r Y ≤ (len D).rk (j.map i) := by
    rw [← hj, ← Length.rk_aid, ← j.map_aid, ← ip, j.map_seq]
    exact (len D).rk_seq_le_left _ _
  have hi' : (j.map i).range ≤ (j.map g).ker := by
    apply Mor.range_le_ker_iff.mpr
    rw [← j.map_seq, ig, j.map_zero]
  rw [j.map_seq, sub_le_iff_le_add]
  apply hi.trans
  rw [← (len D).rk_seq_add _ (j.map f')]
  exact add_le_add le_rfl (((len D).sb_mono
    (le_inf inf_le_right (inf_le_left.trans hi'))).trans loss)

theorem core [FiniteAPI] [ApproxAPI] (hr : Weighting r) (he : Estimates r)
    (allSizes : ∀ t : ℝ, 0 ≤ t → ∃ Y, r Y = t)
    (X : C) (hx : r X = 1) (f : Mor X X)
    {u ε : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (hε : 0 < ε) :
    ∃ (B Y W : C) (i : Mor Y (X ⊗ₒ B)) (g : Mor ((X ⊗ₒ B) ⊗ₒ W) (Y ⊗ₒ W)),
      r B = 1 ∧ r W = 1 ∧ u ≤ r (Y ⊗ₒ W) ∧
      ∀ {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
        (j : TFun C D) (_ : ∀ X, len D (j X) = r X),
        u ≤ (len D).rk (j.map f) →
        (1-ε) * r (Y ⊗ₒ W) ≤ (len D).rk (j.map ((i ≫ₐ f ▷ₐ B) ▷ₐ W ≫ₐ g)) := by
  have hδ : 0 < ε * u / 2 := by positivity
  obtain ⟨B,Y,i,hb,hy,h⟩ := input hr he allSizes X hx f hu hu' hδ
  obtain ⟨W,g,hw,hg⟩ := ApproxAPI.approx hr allSizes (X ⊗ₒ B) Y 1 _ zero_lt_one hδ
  refine ⟨B,Y,W,i,g,hb,hw,?_⟩
  rw [hr.mul, hw, mul_one]
  refine ⟨hy, ?_⟩
  intro D _ _ _ _ j hj hf
  apply le_trans _ (he.output j hj hw _ hg (((len D).rk_le_src _).trans_eq (hj _)))
  linarith only [h j hj hf, mul_le_mul_of_nonneg_left hy hε.le]

end Compression

end OAI.Probability.Langlands.Amal

/-!
# Producing compressed slot tests
-/

namespace OAI.Probability.Langlands.Amal

open scoped Ac

open Words Alg Transverse

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "C" => Words Λ κ A
local notation "S" => Slots Λ κ

private theorem weighting : Weighting (width : C → ℝ) where
  nonneg := width_nonneg
  unit := width_unit
  mul := width_mul
  bip X Y := (len A).bip _ _
  copies ι _ X := by
    change len A (forget _) = _ * len A (forget X)
    rw [(len A).iso (forget.biproIso _), Length.apply_bipro]
    simp

variable [QLinear A] [AllLengths A]

open Compression in
theorem Compression.from_estimates [TensorLawAPI] [FiniteAPI] [ApproxAPI]
    (he : Estimates (width : C → ℝ)) : Compression Λ κ A := by
  intro t u ε hu hu' hε
  obtain ⟨d, f, hf⟩ := (large_lift t.f).exists
  let X := atDeg Λ d t.obj
  have hx : width X = 1 := t.len_one
  obtain ⟨B,Y,W,i,g,hb,hw,hy,h⟩ := core weighting he width_all X hx f hu hu' hε
  let z := (i ≫ₐ f ▷ₐ B) ▷ₐ W ≫ₐ g
  have hp : 0 < width (Y ⊗ₒ W) := hu.trans_le hy
  obtain ⟨s,hs⟩ := exists_test_of_end (strip z) hp
  refine ⟨s, ?_⟩
  intro M T
  constructor
  · apply (mul_le_mul_of_nonneg_left hy (T.rk_nonneg M s.f)).trans
    unfold width
    rw [← hs]
    unfold z
    rw [strip_seq]
    apply (T.rk_seq_le_left M _ _).trans
    rw [Env.rk_strip_right, hw, mul_one, strip_seq]
    apply (T.rk_seq_le_right M _ _).trans
    rw [Env.rk_strip_right, hb, mul_one, hf]
  · intro hc ht
    obtain ⟨V,hV⟩ := hc.venue
    have hr : u ≤ (len V.D).rk (V.i.map f) := by rw [hV, hf]; exact ht
    apply (mul_le_mul_iff_left₀ hp).mp
    unfold width
    rw [← hs, ← hV]
    exact h V.i V.size hr

end OAI.Probability.Langlands.Amal
