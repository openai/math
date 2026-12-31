module

public import OAI.NumberTheory.Langlands.LocalRecipe.WideEquiv
public import OAI.NumberTheory.Langlands.LocalRecipe.Star
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
public import OAI.NumberTheory.Langlands.TensorStrict

/-!
# Mixture: tensor comparison across width conventions

Same descent argument as NSA.Local.{Tensor,Star}, here combining the checks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open CategoryTheory.Langlands

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

private theorem invert_by_len {A B : Ac} [Abel A] [Abel B] [Measured B]
    (S : Serre A) (F : AF A B) (e : F.RightExact ∨ F.LeftExact)
    (n : ∀ X, S.null X → IsZeroA (F X))
    (m : ∀ ⦃X Y : A⦄ ⦃f : Mor X Y⦄, f.Monic → len B (F X) ≤ len B (F Y))
    (p : ∀ ⦃X Y : A⦄ ⦃f : Mor X Y⦄, f.Epic → len B (F Y) ≤ len B (F X)) :
    F.Inverts S.Weak := by
  intro X Y f w
  have k := n _ w.1
  have c := n _ w.2
  rw [(len_faithful B).isIso_iff]
  rcases e with e|e
  · have h := (e f.exact_range f.range.proj_epic).1.epic_iff.mpr (c.eq_to _)
    have g := (e f.short_factor.exact f.factor_epic).1.monic_iff.mpr (k.eq_from _)
    rw [Length.rk_epic _ h]
    exact ⟨le_antisymm (Length.epic_le _ h)
      ((Length.monic_le _ g).trans (m f.range.incl_monic)), rfl⟩
  · have h := (e f.exact_ker f.ker.incl_monic).1.monic_iff.mpr (k.eq_from _)
    have g := (e f.range.short.exact f.range.incl_monic).1.epic_iff.mpr (c.eq_to _)
    rw [Length.rk_monic _ h]

    exact ⟨rfl, le_antisymm (Length.monic_le _ h)
      ((Length.epic_le _ g).trans (p f.factor_epic))⟩

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)

section

variable [∀ i, SemTensor (C i)]
variable (prod : ∀ i e (X Y : C i) t, (evlen e).profile (X ⊗ₒ Y) t =
  (evlen e).profile X t * (evlen e).profile Y t)

include prod in
theorem wider_mul : R.wider.full.MulClosed := by
  suffices h : ∀ (x y : ∀ i, C i), R.Wide x → R.Wide y → R.Wide (fun i => x i ⊗ₒ y i) from
    ⟨fun {x y} => h x y⟩
  intro x y hx hy
  obtain ⟨d, hd, w⟩ := hx.1
  refine ⟨⟨d, hd, ?_⟩, hx.2.of_product hy.2 (fun i e => prod i e _ _ 0)⟩
  filter_upwards [w] with i hi
  filter_upwards [hi] with e he
  rw [prod, he, zero_mul]

variable [Serre.Available.{max u v}]

variable [R.wider.full.MulClosed]
variable (ex : (∀ i (x : C i), (tLeft x).RightExact) ∨
  (∀ i (x : C i), (tLeft x).LeftExact))

include ex in
theorem wider_side (X : R.wider.Seq) :
    ((tLeft X).seq R.wider.q).RightExact ∨ ((tLeft X).seq R.wider.q).LeftExact := by
  rcases ex with t|t
  · refine Or.inl (AF.RightExact.seq ?_ R.wider.q_exact.rightExact)
    intro Y Z W f g h hg
    have h' (i) := t i (R.wider.eval i X) ((R.wider.seq_exact_iff ..).mp h i)
      ((R.wider.seq_epic_iff _).mp hg i)
    rw [R.wider.seq_exact_iff, R.wider.seq_epic_iff]
    exact ⟨fun i => (h' i).1, fun i => (h' i).2⟩
  · refine Or.inr (AF.LeftExact.seq ?_ R.wider.q_exact.leftExact)
    intro Y Z W f g h hf
    have h' (i) := t i (R.wider.eval i X) ((R.wider.seq_exact_iff ..).mp h i)
      ((R.wider.seq_monic_iff _).mp hf i)
    rw [R.wider.seq_exact_iff, R.wider.seq_monic_iff]
    exact ⟨fun i => (h' i).1, fun i => (h' i).2⟩

include prod ex in
theorem wider_monoidal : R.wider.Monoidal := by
  let E := R.wider.eval
  let q := R.wider.q
  let ℓ := len R.wider.cat
  have bound (X Y : R.wider.Seq) (b : ℝ)
      (h : ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, ∀ t,
        (evlen e).profile (E i X) t ≤ b * (evlen e).profile (E i Y) t) :
      ℓ (q X) ≤ b * ℓ (q Y) :=
    le_of_tendsto_of_tendsto (R.wider_transfers (q X))
      ((R.wider_transfers (q Y)).const_mul b) (h.mono fun i => R.mean_le_mul i _ _ b)
  constructor
  intro X Y Z f w
  let F := (tLeft X).seq q
  have mono (A B : R.wider.Seq)
      (h : ∀ i e t, (evlen e).profile (E i A) t ≤ (evlen e).profile (E i B) t) :
      ℓ (F A) ≤ ℓ (F B) := by
    rw [← one_mul (ℓ (F B))]
    refine bound (X ⊗ₒ A) (X ⊗ₒ B) 1 (Eventually.of_forall fun i =>
      Eventually.of_forall fun e t => ?_)
    change (evlen e).profile (E i X ⊗ₒ E i A) t ≤ 1 * (evlen e).profile (E i X ⊗ₒ E i B) t
    rw [prod, prod, one_mul]
    exact mul_le_mul_of_nonneg_left (h i e t) (Length.profile_nonneg ..)
  rw [← R.wider.quo.map_isIso_iff]
  refine invert_by_len R.wider.negligible F (R.wider_side ex X) ?_ ?_ ?_ w
  · intro A h
    apply len_faithful _
    apply le_antisymm _ (ℓ.nonneg _)
    have l : ℓ (q A) = 0 := ℓ.isZero ((R.wider.quo.null_iff_isZero _).mp h)
    have hw : R.Wide (fun i => E i X) := R.wider.ok_eval X
    obtain ⟨b,hb⟩ := hw.2
    rw [← mul_zero b, ← l]
    refine bound (X ⊗ₒ A) A b ?_
    filter_upwards [hb] with i hi
    filter_upwards [hi] with e he
    intro t
    change (evlen e).profile (E i X ⊗ₒ E i A) t ≤ _
    rw [prod]
    refine mul_le_mul_of_nonneg_right ?_ (Length.profile_nonneg ..)
    rw [← Length.profile_clamp]
    exact ((evlen e).profile_anti _ (le_max_right ..)).trans he
  · intro A B g hg
    exact mono A B (fun i e => (evlen e).profile_monic ((R.wider.eval_exact i).map_monic hg))
  · intro A B g hg
    exact mono B A (fun i e => (evlen e).profile_epic ((R.wider.eval_exact i).map_epic hg))

theorem widen_strict [R.plan.full.MulClosed] [R.plan.Monoidal] [R.wider.Monoidal] :
    ∃ F : STFun R.cat R.wider.cat, F.toAF = R.widen ∧ F.Strict :=
  ⟨R.plan.sendST R.wider R.plan.evalST R.wider_pass, rfl, fun _ _ => IsoA.isRefl_refl _⟩

end

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]

instance : R.wider.full.MulClosed := R.wider_mul (fun _ => profile_tensor)

section

variable [Serre.Available.{max u v}]

instance : R.wider.Monoidal :=
  R.wider_monoidal (fun _ => profile_tensor) (.inl fun _ => TailTensor.rightExact)

theorem widen_tensor :
    ∃ F : STFun R.cat R.wider.cat, F.toAF = R.widen ∧ F.Strict :=
  R.widen_strict

end

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]

theorem wider_star_mul :
    letI : ∀ i, SemTensor (C i) := fun _ => StarTensor.alt
    R.wider.full.MulClosed :=
  @wider_mul _ _ _ _ _ _ _ R (fun _ => StarTensor.alt) (fun _ => profile_star)

variable [Serre.Available.{max u v}]

theorem wider_star_monoidal :
    @ULPlan.Monoidal _ _ _ _ R.wider (fun _ => StarTensor.alt) R.wider_star_mul :=
  @wider_monoidal _ _ _ _ _ _ _ R (fun _ => StarTensor.alt)
    (fun _ => profile_star) _ R.wider_star_mul (.inr fun _ => WindowTensor.leftExact)

instance : StarTensor R.wider.cat where
  alt := @ULPlan.instSemTensorCat _ _ _ _ R.wider (fun _ => StarTensor.alt)
    R.wider_star_mul _ R.wider_star_monoidal

theorem widen_star :
    letI : SemTensor R.cat := StarTensor.alt
    letI : SemTensor R.wider.cat := StarTensor.alt
    ∃ F : STFun R.cat R.wider.cat, F.toAF = R.widen ∧ F.Strict :=
  @widen_strict _ _ _ _ _ _ _ R (fun _ => StarTensor.alt) _
    R.wider_star_mul R.star_mul R.star_monoidal R.wider_star_monoidal

end OAI.NumberTheory.Langlands.LocalRecipe
