module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Chevalley
public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorWords

/-!
# Uniform tester in negative tensor construction

Given uniform-expression projective tester as in reconstruction,
there's also one in dual tensors. Read the matrix coefficients
via moment vectors in negative constructions, after multiplication
by a common power of the inverse determinant.

Uses our older Chevalley machinery; compare Reconstruction.Test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line
open Matrix Groups MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

open Test TPower

/-- Permutationally a sum of dual powers. -/
def Negative (e : TensorExpr) := ∃ f, e.Permutes f ∧ SumPowers f

variable {e f : TensorExpr}

namespace Negative

lemma literal (h : SumPowers e) : Negative e := ⟨_,.refl,h⟩
lemma one : Negative .one := literal (.power 0)

lemma plus (he : Negative e) (hf : Negative f) : Negative (e.plus f) := by
  obtain ⟨_,p,h⟩ := he
  obtain ⟨_,q,k⟩ := hf
  exact ⟨_,p.plus q,h.plus k⟩

lemma perm (p : e.Permutes f) (h : Negative f) : Negative e := by
  obtain ⟨_,q,k⟩ := h
  exact ⟨_,p.trans q,k⟩

lemma cons (hf : Negative f) : Negative (.tens (.dual .x) f) := by
  obtain ⟨a,p,h⟩ := hf
  apply perm (.tens .refl p)
  clear p
  induction h with
  | power i => exact literal (.power (i+1))
  | plus _ _ ih jh => exact perm .tens_plus (ih.plus jh)

lemma leaf : Negative (.dual .x) :=
  perm (.symm (.trans .comm .one_tens)) (cons one)

lemma tens (he : Negative e) (hf : Negative f) : Negative (e.tens f) := by
  obtain ⟨_,p,h⟩ := he
  apply perm (.tens p .refl)
  clear p
  induction h with
  | power i =>
    induction i with
    | zero => exact perm .one_tens hf
    | succ i ih => exact perm .assoc (cons ih)
  | plus _ _ ih jh => exact perm .plus_tens (ih.plus jh)

lemma of_positive (he : e.Positive) : Negative e.dual := by
  induction he with
  | x => exact leaf
  | one => exact perm .dual_one one
  | plus _ _ ih jh => exact perm .dual_plus (ih.plus jh)
  | tens _ _ ih jh => exact perm .dual_tens (ih.tens jh)

lemma combine_all (l : List TensorExpr) (h : ∀ e ∈ l, Negative e) :
    Negative (combine l) := by
  induction l with
  | nil => exact one
  | cons e _ ih =>
    exact (h _ (.head ..)).plus (ih (fun f hf => h _ (.tail _ hf)))

end Negative

lemma eval_dual_arg (e : TensorExpr) (g : GL n ℂ) :
    e.eval (glDual g) = e.dual.eval g := by
  induction e with
  | x => rfl
  | one => exact (map_one glDual).symm
  | plus _ _ ih jh =>
    rw [TensorExpr.eval_plus, ih, jh, TensorExpr.eval_dual (TensorExpr.plus ..),
      TensorExpr.eval_plus, glDual_glSum]
    rfl
  | tens _ _ ih jh => rw [TensorExpr.eval_tens, ih, jh]; rfl
  | dual _ ih => rw [TensorExpr.eval_dual, ih]; rfl

variable (n) in
/-- Wedge as in Test.wedge, now keeping negativity. -/
lemma negative_wedge (he : e.Positive) :
    ∃ f, Negative f ∧
      ∀ (G : Subgroup (GL n ℂ)) (S : Submodule ℂ (e.idx n → ℂ)),
      DefinedOver ℚ (SetLike.coe S) →
      (∀ g, g ∈ G ↔ MatStable (e.eval (glDual g)).val S) → Test.Line G f := by
  choose f i hp hi using e.exists_power n
  refine ⟨combine ((List.range (Fintype.card (e.idx n) + 1)).map
    (fun r => (f r).dual)), Negative.combine_all _ ?_, fun G S hS hG => ?_⟩
  · intro _ hf
    obtain ⟨r,-,rfl⟩ := List.mem_map.mp hf
    exact .of_positive (hp r he)
  let r := Module.finrank ℂ S
  have hr : r ≤ Fintype.card (e.idx n) := by simpa using S.finrank_le
  apply combine_spec (List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨v,hv,hn,hw⟩ := hS.plucker_tensor r rfl
  refine line_iff.mpr ⟨v ∘ i r, fun σ hσ => congrArg (· ∘ i r) (hv σ hσ),
    fun h => hn ((i r).surjective.injective_comp_right h), fun g => ?_⟩
  rw [hG, hw, ← eval_dual_arg, hi, submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.self_comp_symm, Function.comp_id,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr (fun _ => (i r).surjective.injective_comp_right.eq_iff.symm)

private lemma read_cleared {ι : Type} [Fintype ι] (a : ι → GL n ℂ → ℂ)
    (ha : ∀ i, Regular (a i)) :
    ∃ (μ : Moment n) (d : ℕ), μ.e.Positive ∧
      ∀ i, ∃ L : (μ.idx → ℂ) →ₗ[ℂ] ℂ, ∀ g : GL n ℂ,
        L ((μ.e.eval g).val *ᵥ μ.value 1) = g.val.det ^ d * a i g := by
  classical
  choose p b hp hb using fun i => principalChart_GL.exists_mul_pow (ha i)
  let d := Finset.univ.sup b
  let q i := ((hp i).mul (principalChart_GL.regular_d.pow (d - b i))).coord
  obtain ⟨μ,hp,hw,hr⟩ := Moment.exists_positive_reads_finset (Finset.univ.image q)
  refine ⟨μ,d,hp,fun i => ?_⟩
  obtain ⟨v,hv⟩ := hr (q i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨dotProductEquiv ℂ _ v, fun g => ?_⟩
  change v ⬝ᵥ _ = _
  rw [show (μ.e.eval g).val *ᵥ _ = _ from hw g, ← hv]
  change p i g.val * _ = _
  rw [← hb, mul_assoc, ← pow_add, Nat.add_sub_of_le
    (show b i ≤ d from Finset.le_sup (f := b) (Finset.mem_univ i)), mul_comm]

variable (n) in
private lemma read_dual (e : TensorExpr) :
    ∃ (μ : Moment n)
      (L : (μ.idx → ℂ) →ₗ[ℂ] Matrix (e.idx n) (e.idx n) ℂ),
      μ.e.Positive ∧ ∀ g : GL n ℂ, ∃ c : ℂ, c ≠ 0 ∧
      L ((μ.e.dual.eval g).val *ᵥ μ.value 1) = c • (e.eval g).val := by
  obtain ⟨μ,d,hp,h⟩ := read_cleared
    (fun ij : e.idx n × e.idx n => fun g : GL n ℂ => (e.eval (glDual g)).val ij.1 ij.2)
    (fun _ => (e.regular_eval.comp regular_glDual).units_val.matrix_apply _ _)
  choose L hL using h
  refine ⟨μ, LinearMap.pi (fun i => LinearMap.pi (fun j => L (i,j))), hp,
    fun g => ⟨_, pow_ne_zero d (principalChart_GL.ne_zero (glDual g)), ?_⟩⟩
  rw [← eval_dual_arg]
  exact Matrix.ext (fun i j => hL (i,j) _)

variable (n) in
/-- Uniform expression conversion. -/
lemma negative_of_any (e : TensorExpr) :
    ∃ f, Negative f ∧ ∀ G : Subgroup (GL n ℂ),
      DefinedOver ℚ (SetLike.coe G) → Test.Line G e → Test.Line G f := by
  obtain ⟨μ,L,hp,hL⟩ := read_dual n e
  obtain ⟨f,hf,h⟩ := negative_wedge n hp
  refine ⟨f,hf,fun G hG tst => ?_⟩
  obtain ⟨x,-,-,hx⟩ := line_iff.mp tst
  let H := G.map μ.e.dual.eval
  have hH : DefinedOver ℚ (SetLike.coe H) :=
    hG.image (fun σ _ => μ.e.dual.twist_eval σ)
  have hd : DefinedOver ℚ {μ.value (1 : GL n ℂ)} := by
    rw [definedOver_singleton_iff, μ.value_one]
    exact fun σ _ => funext fun _ => map_intCast σ _
  refine h G _ (hH.glOrbitSpan hd) (fun g => ?_)
  rw [eval_dual_arg]
  let M := ((Matrix.mulVecBilin ℂ ℂ).flip x).comp L
  let V := (ℂ ∙ x).comap M
  have iff (a : GL n ℂ) : (μ.e.dual.eval a).val *ᵥ μ.value 1 ∈ V ↔ a ∈ G := by
    obtain ⟨c,hc,e⟩ := hL a
    change L _ *ᵥ x ∈ ℂ ∙ x ↔ _
    rw [e, smul_mulVec, Submodule.smul_mem_iff _ hc, hx]
  have span : glOrbitSpan H {μ.value 1} ≤ V := by
    rw [glOrbitSpan_le]
    rintro _ ⟨a,ha,rfl⟩ _ rfl
    exact (iff a).mpr ha
  exact ⟨fun hg => matStable_glOrbitSpan H _ ⟨_,hg,rfl⟩, fun hs =>
    (iff g).mp (span (hs (mem_glOrbitSpan _ _ rfl)))⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line
