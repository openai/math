module

public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Numeric
public import OAI.NumberTheory.Langlands.AG.FTSepTools
public import OAI.NumberTheory.Langlands.AG.Length
public import OAI.NumberTheory.Langlands.AG.QC.TensorExact
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.QC.QCLocus
public import OAI.NumberTheory.Langlands.AG.QC.FiniteSES
public import OAI.NumberTheory.Langlands.AG.ExactAPI

/-!
# Numerical nilpotence

An Euler finite difference of degree above support dimension vanishes.
Use that tensoring by a line acts as identity on the dimension-graded
pieces in G (by composition lengths).
-/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
namespace OAI.NumberTheory.Langlands.LatticeModifications.Euler
open AG QC Space

variable {k : Type} [Field k] {X : Space k} {M N P : QC X}

lemma integrate_iso (i : M ≅ N) (a : R X) : integrate M a = integrate N a := by
  induction a using induction with
  | line L =>
    rw [integrate_e, integrate_e, chi_iso (QC.tensorIso i (Iso.refl _))]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | smul r a ha => rw [map_smul, map_smul, ha]

lemma integrate_e_mul (L : Line X) (a : R X) :
    integrate M (e L.cls * a) = integrate (M.tensor L.sheaf) a := by
  induction a using induction with
  | line H =>
    rw [← e_add, ← Line.cls_mul, integrate_e, integrate_e, chi_iso (tensorAssoc _ _ _)]
    rfl
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | smul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha]

lemma coh_tensor {s : Set X.Pt} (L : Line X) (h : M.CohOn s) : (M.tensor L.sheaf).CohOn s :=
  ⟨h.finite.tensor L.isLine.isBundle.isFinite, by
   rw [smallSupport_tensor]
   exact Set.inter_subset_left.trans h.support⟩


lemma cycle_tensor (M : QC X) (L : Line X) (i : ℤ) : (M.tensor L.sheaf).cycle i = M.cycle i := by
  suffices h : (M.tensor L.sheaf).coeff i = M.coeff i by rw [cycle, cycle, h]
  funext x
  obtain ⟨e⟩ := Line.Frame.nonempty L (stalkPoint x)
  have len : (M.tensor L.sheaf).stalkLength x = M.stalkLength x :=
    LinearEquiv.length_eq ((TensorProduct.congr (LinearEquiv.refl _ (M.obj _))
      e.coeffL).trans (TensorProduct.rid _ _))
  rw [coeff, coeff, qLength, qLength, len]

section
variable [HigherAPI] [ProperAPI] (hp : Proper (toPt X))
include hp

lemma integrate_rel {f : M ⟶ N} {g : N ⟶ P} (h : SEPair f g)
    (hm : M.IsFinite) (hn : N.IsFinite) (hq : P.IsFinite) (a : R X) :
    integrate N a = integrate M a + integrate P a := by
  have := hp.ftSep
  induction a using induction with
  | line L =>
    have hf := L.isLine.isBundle.isFinite
    have := L.isLine.isBundle.isFlat.tensorRight_leftExact
    rw [integrate_e, integrate_e, integrate_e, ← Int.cast_add]
    exact congrArg _ (add_chi hp (h.map (tensorRight L.sheaf)) (hm.tensor hf)
      (hn.tensor hf) (hq.tensor hf))
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
  | smul r a ha => rw [map_smul, map_smul, map_smul, ha, smul_add]


lemma additive (s : Set X.Pt) (a : R X) :
    K0.IsAdditive (CohOn s) (fun M => integrate M a) where
  iso _ _ e := integrate_iso e _
  rel h ha hb hc := integrate_rel hp (SEPair.of h) ha.finite hb.finite hc.finite a

lemma integrate_of_cycle [GLengthExact k] {i : ℤ} {a : R X}
    (h : ∀ N : QC X, N.CohOn (dimLE X (i-1)) → integrate N a = 0)
    (hm : M.CohOn (dimLE X i)) (hn : N.CohOn (dimLE X i))
    (eq : M.cycle i = N.cycle i) :
    integrate M a = integrate N a := by
  have := hp.ftSep
  obtain ⟨w, hw⟩ := GLengthExact.cycle_exact X i (G.cl _ M - G.cl _ N)
    (by rw [map_sub, G.cycle_cl hm, G.cycle_cl hn, eq, sub_self])
  have he := additive hp (dimLE X i) a
  rw [← K0.lift_cl he hm, ← K0.lift_cl he hn, ← sub_eq_zero, ← map_sub, ← hw]
  clear hw
  induction w using K0.induction with
  | cl P hP =>
    have hi := dimLE_mono (X := X) (show i-1 ≤ i by omega)
    rw [G.incl_cl hi hP, K0.lift_cl he (hP.mono hi), h _ hP]
  | _ => simp [*]

end


lemma succ_induction {P : R X → Prop} {n : ℕ} {a : R X} (ha : a ∈ I X ^ (n+1))
    (mul : ∀ (L : Line X), ∀ b ∈ I X ^ n, P (c L.cls * b))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) :
    P a := by
  rw [pow_succ'] at ha
  change a ∈ I X • (I X ^ n) at ha
  refine Submodule.smul_induction_on ha ?_ add
  intro x hx
  change ∀ b ∈ I X ^ n, P (x*b)
  change x ∈ Submodule.span (R X) (Set.range c) at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,rfl⟩ := h
    exact Pic.inductionOn l mul
  | zero =>
    intro b _
    rw [zero_mul]
    exact zero
  | add x y _ _ hx hy =>
    intro b hb
    rw [add_mul]
    exact add _ _ (hx b hb) (hy b hb)
  | smul t x _ hx =>
    intro b hb
    rw [smul_eq_mul, mul_comm t, mul_assoc]
    exact hx _ (Ideal.mul_mem_left _ _ hb)

variable [HigherAPI] [ProperAPI] [GLengthExact k]

lemma vanishing (hp : Proper (toPt X)) {n : ℕ} {a : R X}
    (hm : M.CohOn (dimLE X (n-1))) (ha : a ∈ I X ^ n) : integrate M a = 0 := by
  induction n generalizing M a with
  | zero =>
    refine (additive hp _ a).zero hm (hm.finite.eq_empty.mp ?_)
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have : iDim x ≤ (0 : ℕ) - 1 := hm.support hx
    have := iDim_nonneg x
    omega
  | succ n ih =>
    rw [Nat.cast_succ, add_sub_cancel_right] at hm
    refine succ_induction (P := fun x => integrate M x = 0) ha ?_ (map_zero _) ?_
    · intro L b hb
      rw [c, ← Line.cls_dual, sub_mul, one_mul, map_sub, integrate_e_mul, sub_eq_zero]
      exact integrate_of_cycle hp (fun _ h => ih h hb) hm (coh_tensor _ hm)
        (cycle_tensor _ _ _).symm
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]

lemma deg_vanish {n : ℕ} (h : ProperDim X n) {a : R X} (ha : a ∈ I X ^ (n+1)) :
    deg X a = 0 := by
  have := h.proper.ftSep
  refine vanishing h.proper ?_ ha
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hf : (QC.unit X).IsFinite := (Line.one X).isLine.isBundle.isFinite
  exact hf.cohOn.mono ((dim_le_nat (GLengthAPI.dim_finite X) n).mp h.dim_le)

lemma Same.deg_eq {n : ℕ} (h : ProperDim X n) {a b : R X} (hab : Same n a b) :
    deg X a = deg X b :=
  sub_eq_zero.mp ((map_sub (deg X) a b).symm.trans (deg_vanish h hab.diff))

end OAI.NumberTheory.Langlands.LatticeModifications.Euler

