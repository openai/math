module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.OneCorner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.KernelBelow
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ED.Family

/-! # Nonnegativity of mixed excess -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace


open Renewal Width

variable {R : Arith} [R.Compatible] [DeviationAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma tensor_below (A X Y : R.B) {f : Mor (R.obj X) (R.obj Y)} {t}
    (he : f.Epic) (hk : KernelBelow f t)
    (n : (A : R.Bundle).Neutral) :
    KernelBelow (aid (R.obj A) ⊗ₐ f) t := by
  have : IsBundle (R.obj X) := inferInstanceAs (IsBundle (X : R.Bundle).obj)
  let K := Bundle.of f.ker.obj
  have hd : K.dPlus t = 0 := le_antisymm
    ((KernelBelow.iff_dPlus K _ f.ker.incl_monic f.exact_ker).mp hk) (K.dPlus_nonneg _)
  have s : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, he⟩
  have k := R.exact_left (A : R.Bundle).obj s
  apply (KernelBelow.iff_dPlus (Bundle.tensor A K) _ k.monic k.exact).mpr
  have a : (A : R.Bundle).dPlus 0 = 0 := by
    let b : R.Bundle := A
    exact le_antisymm ((b.dPlus_le_dAbs _).trans (b.neutral_iff_dAbs.mp n).le)
      (b.dPlus_nonneg _)
  simpa [hd, a] using (A : R.Bundle).dPlus_tensor_le K 0 t

variable [Division] [Division.Laws] [PencilExtension.{0}]
variable {d e : Type} [Fintype d] [Fintype e]

variable {s : Scalar R} {D : Set (Width d)} {E : Set (Width e)}
variable {A : Diagram d R.B} {T S : Diagram e R.B}
variable {X Y : Diagram (d ⊕ e) R.B}

def excess (X Y : Diagram (d ⊕ e) R.B) (ν : ℝ) (W : Width (d ⊕ e)) : ℝ :=
  bdeg (Y W) - bdeg (X W) - ν * (brank (X W) - brank (Y W))

set_option backward.isDefEq.respectTransparency.types false in
lemma excess_nonneg (hs : s.Valid) (hd : Upper D) (he : Upper E)
    (zd : 0 ∈ D) (ze : 0 ∈ E)
    (hx : Box s D E A T X)
    (hy : Box s D E A S Y)
    {a : ∀ V, Mor (T V) (S V)} (ha : T.Natural S E a)
    (neutral : ∀ U ∈ D, (A U : R.Bundle).Neutral)
    {ν : ℝ}
    (low : ∀ y, (∀ i, 0 ≤ y i) →
      (R.obj.map (a (diag y))).Epic ∧ KernelBelow (R.obj.map (a (diag y))) (-ν))
    {W} (hw : W ∈ pd _) :
    0 ≤ excess X Y ν W := by
  classical
  have id : A.Natural A D (fun _ => aid _) := by intro U U' _ _ f; simp
  obtain ⟨f,hf,b⟩ := boxNatural hs.effective hd.domain he.domain hx hy id ha
  have fits {U V} (u : U ∈ D) (v : V ∈ E) :
      Fits (splitIso hx u v) (splitIso hy u v)
        (R.obj.map (f (U.sum V))) (aid _ ⊗ₐ R.obj.map (a V)) :=
    (b u v).map R.obj
  have ep : (R.obj.map (f ((0 : Width d).sum 0))).Epic := by
    apply Mor.Epic.of_seq (f := (splitIso hx zd ze).symm.hom)
    rw [← (fits zd ze).symm.eq]
    have e : (R.obj.map (a 0)).Epic := by
      rw [← diag_zero]
      exact (low 0 (fun _ => le_rfl)).1
    exact ((R.exact_left (A 0 : R.Bundle).obj).map_epic e).seq
      (splitIso hy zd ze).inv_epic
  rw [sum_zero_zero] at ep
  have ze' := zero_mem_joint zd ze
  have epi := hy.pencil.epic_up hs.effective (hd.joint he) (sends s) hf ze'
    (V := W) (by simpa using Positive.nonneg hw) ep
  have ker : KernelBelow (R.obj.map (f W)) (-ν) := by
    obtain ⟨z,hz,k⟩ := larger_diagonal (W.corner Sum.inl)
    let U := diag z + (1 : Width d)
    have u : U ∈ D := hd.add (diag_mem hd.domain zd hz) positive_one.nonneg
    obtain ⟨y,hy',larger⟩ := larger_pair (W := W) (X := U)
      (by simpa [U, add_comm, add_sub_assoc] using positive_one.add_nonneg k)
    have v := diag_mem he.domain ze hy'
    apply ker_down hs.effective (hd.joint he) hx.pencil hf
      (pd_mem (hd.joint he) ze' hw) larger
    have l := low y (fun i => (hy' i).le)
    exact (tensor_below _ _ _ l.1 l.2 (neutral _ u)).mono
      (splitIso hx u v).hom_monic (fits u v).eq
  unfold excess
  rw [brank_eq,brank_eq]
  have h := ker.deg epi
  change bdeg _ ≤ _ + bdeg _ at h
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
