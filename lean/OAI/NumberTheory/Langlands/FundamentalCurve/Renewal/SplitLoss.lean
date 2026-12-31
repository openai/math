module

public import OAI.NumberTheory.Langlands.ED.PencilPath
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Propagation of losses

Between pencil modules at joint widths, consider a natural map
`A → B₁ ⊕ B₂` which is mono on split widths. Suppose that on
split widths the rank loss is zero, degree loss a constant (both
losses = target minus source). Then the same holds everywhere:
monicity propagates; rank loss, hence also degree loss, is
nonnegative; each varies affinely along square steps, hence must
be monotone along the cofinal system of splits.
This will allow us to reason on a broad slot using two pieces.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped Ac

variable {d : Type} [Fintype d]
variable {D : Set (Width d)}

/-- An invariant varying affinely along square steps on an upper domain. -/
def StepAffine (D : Set (Width d)) (f : Width d → ℝ) : Prop :=
  ∀ ⦃W⦄, W ∈ D → ∀ x,
    2 * f (W + twice x) = f W + f (W + twice x + twice x)

namespace StepAffine

variable {f g : Width d → ℝ}

omit [Fintype d] in
theorem add (h : StepAffine D f) (k : StepAffine D g) :
    StepAffine D (fun W => f W + g W) :=
  fun _ hw x => by linarith [h hw x, k hw x]

omit [Fintype d] in
theorem sub (h : StepAffine D f) (k : StepAffine D g) :
    StepAffine D (fun W => f W - g W) :=
  fun _ hw x => by linarith [h hw x, k hw x]

theorem mono (h : StepAffine D f) (hd : Upper D) (hl : ∀ W ∈ D, 0 ≤ f W)
    {W V} (hw : W ∈ D) (hle : Width.Nonneg (V-W)) : f W ≤ f V := by
  refine hd.path_induction hw hle (fun X => f W ≤ f X) (fun U hu x _ _ ih =>
    ih.trans ?_) le_rfl
  have hp : Width.Nonneg (twice x) := (Width.nonneg_sq _).smul (by norm_num)
  have hn (n : ℕ) {X} (hx : X ∈ D) :
      (n : ℝ) * (f X - f (X + twice x)) ≤ f X := by
    induction n generalizing X with
    | zero => simpa using hl X hx
    | succ n ihn =>
      rw [Nat.cast_succ]
      have fall : f X - f (X + twice x) = f (X + twice x) - f (X + twice x + twice x) :=
        by linarith [h hx x]
      rw [add_mul, fall]
      linarith [ihn (hd.add hx hp)]
  by_contra! hbad
  obtain ⟨n,hn'⟩ := exists_nat_gt (f U / (f U - f (U + twice x)))
  exact (hn n hu).not_gt ((div_lt_iff₀ (sub_pos.mpr hbad)).mp hn')

variable {e : Type} [Fintype e] {E : Set (Width e)}

theorem constant (hd : Upper D) (he : Upper E) {f : Width (d ⊕ e) → ℝ}
    (h : StepAffine (joint D E) f)
    (hl : ∀ W ∈ joint D E, 0 ≤ f W)
    {c : ℝ} (hc : ∀ W ∈ D, ∀ V ∈ E, f (W.sum V) = c)
    {X} (hx : X ∈ joint D E) :
    f X = c := by
  apply le_antisymm
  · obtain ⟨W,hw,V,hv,h'⟩ := hd.exists_split_larger he X
    rw [← hc W hw V hv]
    exact h.mono (hd.joint he) hl hx h'
  · obtain ⟨W,hw,V,hv,h'⟩ := (hd.mem_joint he _).mp hx
    rw [← hc W hw V hv]
    exact h.mono (hd.joint he) hl (sum_mem_joint hw hv) h'

end StepAffine

variable {R : Arith} {s : Scalar R}

/-- Through the realization functor from bundles. -/
theorem sends (s : Scalar R) : SendsShort s.target R.obj :=
  fun _ _ _ _ _ h => h

theorem price_split {X Y : R.B} (e : IsoA X Y) :
    brank X = brank Y ∧ bdeg X = bdeg Y :=
  ⟨R.rank_iso (R.gen.iso e), R.deg_iso (R.obj.iso e)⟩

theorem brank_eq (X : R.B) : brank X = R.rk (R.obj X) :=
  (R.rank_iso (X : R.Bundle).iso).symm

theorem rank_tensor (X Y : R.B) : brank (X ⊗ₒ Y) = brank X * brank Y :=
  R.rank_tensor ..

set_option backward.isDefEq.respectTransparency.types false in
theorem degree_tensor (X Y : R.B) :
    bdeg (X ⊗ₒ Y) = brank X * bdeg Y + bdeg X * brank Y := by
  rw [brank_eq, brank_eq]
  exact R.deg_tensor ..

variable [Division] [PencilExtension.{0}]

section

variable (ht : s.target.Effective) (hd : Upper D)
variable {A : Diagram d R.B} (ha : IsPencil s.target D A)
include ht hd ha

theorem rank_affine : StepAffine D (fun W => brank (A W)) := by
  intro W hw x
  have h := R.rk_exact (ha.sq_short ht hd (sends s) hw x)
  rw [R.rk_bip] at h
  simp only [two_mul, brank_eq]
  exact h

theorem degree_affine : StepAffine D (fun W => bdeg (A W)) := by
  intro W hw x
  have h := R.deg_exact (ha.sq_short ht hd (sends s) hw x)
  rw [R.deg_bip] at h
  rw [two_mul]
  exact h

end

variable {e : Type} [Fintype e] {E : Set (Width e)}

/-- Loss data: rank loss zero, degree loss specified. -/
structure Prices (x y z : R.B) (c : ℝ) : Prop where
  rank : brank x = brank y + brank z
  degree : bdeg x + c = bdeg y + bdeg z

theorem loss
    (ht : s.target.Effective) (hd : Upper D) (he : Upper E)
    {X Y Z : Diagram (d ⊕ e) R.B}
    (hx : IsPencil s.target (joint D E) X)
    (hy : IsPencil s.target (joint D E) Y)
    (hz : IsPencil s.target (joint D E) Z)
    {f : ∀ W, Mor (X W) (Y W)} {g : ∀ W, Mor (X W) (Z W)}
    (hf : X.Natural Y (joint D E) f)
    (hg : X.Natural Z (joint D E) g)
    (hm : ∀ W ∈ D, ∀ V ∈ E, let U := W.sum V
      (bip.lift (R.obj.map (f U)) (R.obj.map (g U))).Monic)
    {c : ℝ}
    (hc : ∀ W ∈ D, ∀ V ∈ E, let U := W.sum V; Prices (X U) (Y U) (Z U) c)
    {U} (hu : U ∈ joint D E) :
    Prices (X U) (Y U) (Z U) c := by
  have lift (U) (hu : U ∈ joint D E) :
      (bip.lift (R.obj.map (f U)) (R.obj.map (g U))).Monic := by
    let A : Diagram (d ⊕ e) R.B :=
      ⟨fun W => bip (Y W) (Z W), fun a => bip.map (Y.map a) (Z.map a)⟩
    have hn : X.Natural A (joint D E) (fun W => bip.lift (f W) (g W)) := by
      intro W V hw hv a
      dsimp only [A]
      apply bip.ext_in <;> simp [hf hw hv, hg hw hv]
    exact hx.monic_joint ht hd he (sends s) hn hm hu
  have hd' := hd.joint he
  have rank (U) (hu : U ∈ joint D E) : brank (Y U) + brank (Z U) - brank (X U) = 0 := by
    refine StepAffine.constant hd he
      (((rank_affine ht hd' hy).add (rank_affine ht hd' hz)).sub (rank_affine ht hd' hx))
      ?_ ?_ hu
    · intro U hu
      let m := bip.lift (R.obj.map (f U)) (R.obj.map (g U))
      rw [brank_eq, brank_eq, brank_eq, ← R.rk_bip, sub_nonneg,
        R.rk_exact ⟨lift U hu, m.exact_range, m.range.proj_epic⟩]
      exact le_add_of_nonneg_right (R.rk_nonneg _)
    · exact fun W hw V hv => sub_eq_zero.mpr (hc W hw V hv).rank.symm
  refine ⟨(sub_eq_zero.mp (rank U hu)).symm, ?_⟩
  rw [add_comm, eq_sub_iff_add_eq.symm]
  symm
  refine StepAffine.constant hd he
    (((degree_affine ht hd' hy).add (degree_affine ht hd' hz)).sub (degree_affine ht hd' hx))
    ?_ ?_ hu
  · intro U hu
    simp only [sub_nonneg, bdeg, ← R.deg_bip]
    apply R.deg_le_of_monic (lift U hu)
    rw [R.rk_bip, ← brank_eq, ← brank_eq, ← brank_eq]
    exact (sub_eq_zero.mp (rank U hu)).symm
  · intro W hw V hv
    linarith [(hc W hw V hv).degree]

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
