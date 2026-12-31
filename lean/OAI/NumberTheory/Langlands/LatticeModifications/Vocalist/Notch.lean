module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Unclip

/-!
# Woven gaps

The rank product rule, also applied to pointwise meets. In the
one-sided estimate, no rank upper bound is required on the second
argument.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vocalist

open CategoryTheory.Langlands
open Lab Seed

private lemma notch {ι : Type*} {x v w : ι → ℝ} {δ : ℝ}
    (hd : 0 ≤ δ) (hv : ∀ i, 0 ≤ v i) (hvx : ∀ i, v i ≤ x i)
    (hx : ∀ i, x i ≤ w i) (he : ∀ i, x i - v i ≤ δ * w i) (s : Finset ι) :
    (∏ i ∈ s, x i) - (∏ i ∈ s, v i) ≤ δ * s.card * ∏ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h i := (hv i).trans (hvx i)
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one]
    have a := mul_le_mul (he i) (Finset.prod_le_prod₀ (s := s) (fun i _ => hv i)
      (fun i _ => (hvx i).trans (hx i))) (Finset.prod_nonneg fun i _ => hv i)
      (mul_nonneg hd ((h i).trans (hx i)))
    have b := mul_le_mul (hx i) ih (sub_nonneg.mpr
      (Finset.prod_le_prod₀ (fun i _ => hv i) (fun i _ => hvx i))) ((h i).trans (hx i))
    linarith

variable {p : Nat.Primes}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
  (v : Vocalist R p C)
  {a b : Lab K}

private lemma mul_le
    {x x' : v.vox.cuts a} {y y' : v.vox.cuts b} (hx : x ≤ x') (hy : y ≤ y') :
    v.vox.weave.mul x y ≤ v.vox.weave.mul x' y' :=
  (v.rep.fiber.tensIso _ _).sub.monotone (Sb.tensor_mono hx hy)

variable {v} [BT.AptAPI.{0}]

public theorem Valid.rkFor (h : v.Valid) : v.vox.RankLaw := by
  let := h.scalar
  exact h.vocal.rankLaw ..

public lemma Valid.notch (h : v.Valid)
    {ι : Type*} [Fintype ι] {A : ι → Lab K} (p : Parts a A)
    {x y : ∀ i, v.vox.cuts (A i)} {w : ι → ℝ} {δ : ℝ}
    (hd : 0 ≤ δ) (hx : ∀ i, rk (x i) ≤ w i) (he : ∀ i, gap (x i) (y i) ≤ δ * w i) :
    gap (v.vox.weave.weave p x) (v.vox.weave.weave p y) ≤
      δ * Fintype.card ι * ∏ i, w i := by
  have hm := v.vox.weave.mono_weave (mul_le v)
    (fun e => (v.rep.fiber.gate e).sub.monotone) p
  refine (sub_le_sub_left (rk_mono
    (le_inf (hm (inf_le_left (a := x) (b := y))) (hm inf_le_right))) _).trans ?_
  rw [h.rkFor.weave.weave, h.rkFor.weave.weave]
  exact Vocalist.notch hd (fun _ => rk_nonneg _) (fun _ => rk_mono inf_le_left) hx he _

public lemma Valid.mul_notch (h : v.Valid) (x : v.vox.cuts a) (y z : v.vox.cuts b) :
    gap (v.vox.weave.mul x y) (v.vox.weave.mul x z) ≤ rk x * gap y z := by
  rw [gap,gap,mul_sub,h.rkFor.weave.mul,← h.rkFor.weave.mul x (y ⊓ z)]
  exact sub_le_sub_left (rk_mono
    (le_inf (mul_le v le_rfl inf_le_left) (mul_le v le_rfl inf_le_right))) _

omit [BT.AptAPI] in
public lemma Valid.mul_fills (h : v.Valid) {ι : Type*} [Fintype ι]
    (x : v.vox.cuts a) {y : ι → v.vox.cuts b} {q : ℝ} (hy : Fills y q) :
    Fills (fun i => v.vox.weave.mul x (y i)) (rk x * q) := by
  let := h.scalar
  have hx : Fills (fun _ : Unit => x) (rk x) := Fills.of_rank () le_rfl
  refine ((hx.tensor (rk_nonneg _) hy).iso (v.rep.tensIso a b)).of_hits ?_
  rintro ⟨_,i⟩
  refine ⟨i,?_⟩
  change (v.rep.fiber.tensIso _ _).sub (x.tensor (y i)) = _
  rw [v.rep.fiber_tensIso]

end OAI.NumberTheory.Langlands.LatticeModifications.Vocalist
