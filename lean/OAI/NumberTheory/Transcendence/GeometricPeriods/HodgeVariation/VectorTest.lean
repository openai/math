module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.HodgeVariation.UniformGenerators
import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Chevalley
import OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line.Graph.Comparison
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLoci
import all OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticHodgeLoci
import all OAI.NumberTheory.Transcendence.Groups.Hodge.TensorWeightBounds
import OAI.NumberTheory.Transcendence.Groups.RSys.LineChevalley
import OAI.NumberTheory.Transcendence.Groups.ClassNumber.TensorWeights
import OAI.NumberTheory.Transcendence.Groups.Hodge.Growth
import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
import OAI.NumberTheory.Transcendence.Groups.VecDescent

 -- summand syntax

/-!
# Uniform expression for the vector test

Adapted, including close adaptations, from Generic.pointwise
and IsSystemRetract.eval, and from WidthCost (weight bound). Here need
uniformity of the resulting expression, not just existence,
and a scheme conclusion, for a broad class of MHS.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open Groups Matrix OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction

namespace Tow

variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.IteratedPeriods OAI.LinearAlgebra.Matrix ClassNumber

lemma bound {M : MHS n} {b} (hr : Reach M b)
    (e : TensorExpr) {v : e.idx n → ℂ} (nzero : v ≠ 0)
    {i} (hv : v ∈ (M.eval e).piece i) :
    i.1.natAbs ≤ OAI.NumberTheory.Transcendence.Groups.TensorExpr.tensorLength e * b := by
  obtain ⟨w,g,h,eq⟩ := Yard.basis hr
  have act (t : ℂˣ) :
      (weightedBasisHom (fun i => weight e i w) (e.eval g) t).val *ᵥ v = (t ^ i.1).val • v := by
    have he := (M.eval e).action_mulVec (t,1) hv
    rw [MHS.eval_action, ← MHS.mu_apply, eq] at he
    simpa [weightedBasisHom_apply, map_mul, eval_weightDiag, hodgeChar_apply] using he
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (gl_mulVec_ne_zero (e.eval g)⁻¹ nzero)
  have e' : weight e j w = i.1 := by
    refine zpowGroupHom_injective (k := ℂ) (MonoidHom.ext fun t => ?_)
    refine Units.ext (mul_right_cancel₀ hj ?_)
    have he := congrArg ((e.eval g)⁻¹.val *ᵥ ·) (act t)
    rw [mulVec_mulVec, ← Units.val_mul, weightedBasisHom_apply, ← mul_assoc,
        inv_mul_cancel_left, Units.val_mul, weightDiag_val, ← mulVec_mulVec,
        mulVec_smul] at he
    have e₀ := congrFun he j
    rw [mulVec_diagonal] at e₀
    exact e₀
  rw [← e']
  exact OAI.NumberTheory.Transcendence.Groups.natAbs_tensorWeight_le_tensorLength h e j

open OAI.NumberTheory.Transcendence.IteratedPeriods

-- Uniform version of IsSystemRetract.eval
lemma part (I n m : Type) [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (f e : TensorExpr) :
    ∃ g, ∀ (X : RSys ⊤ I n) (Y : RSys ⊤ I m),
      IsSystemRetract X (Y.eval f) → IsSystemRetract (X.eval e) (Y.eval g) := by
  induction e with
  | x => exact ⟨f, fun _ _ h => h⟩
  | one => exact ⟨.one, fun _ _ _ => .id _⟩
  | plus _ _ l r =>
    obtain ⟨g,b⟩ := l
    obtain ⟨g',c⟩ := r
    exact ⟨g.plus g', fun _ _ a => (b _ _ a).sum (c _ _ a)⟩
  | tens _ _ l r =>
    obtain ⟨g,b⟩ := l
    obtain ⟨g',c⟩ := r
    exact ⟨g.tens g', fun _ _ a => (b _ _ a).tens (c _ _ a)⟩
  | dual _ l =>
    obtain ⟨g,b⟩ := l
    exact ⟨g.dual, fun _ _ a => (b _ _ a).dual⟩

def sys (M : MHS n) : RSys ⊤ HT n := ⟨1, M.action⟩

lemma tatePart {M : MHS n} (h : Ballast M) : IsSystemRetract (archTate ⊤) (sys M) := by
  obtain ⟨i,p,hi,hp,k,g⟩ := h
  have t (z : HT) : ((archTate ⊤).T z).val = hodgeChar (-1,-1) z • 1 := by
    ext ⟨⟩ ⟨⟩
    rw [← gl1_val]
    simp [hodgeChar_apply, mul_comm]
  refine ⟨i,p,⟨hi,isRationalPoint_top _, fun z => ?_⟩,
    ⟨hp,isRationalPoint_top _, fun z => ?_⟩, k⟩
  · rw [t, Matrix.mul_smul, Matrix.mul_one]; exact (g z).1.symm
  · rw [t, Matrix.smul_mul, Matrix.one_mul]; exact (g z).2

variable (n)

lemma test (e : TensorExpr) (a : ℤ) :
    ∃ d, ∀ M : MHS n, Ballast M → ∀ v : e.idx n → ℂ,
      IsRationalPoint ℚ v → v ≠ 0 → v ∈ (M.eval e).piece (a,a) →
      (∀ g, g ∈ M.mt ↔ (e.eval g).val *ᵥ v ∈ ℂ ∙ v) →
      Test.Vector M.mt d := by
  obtain ⟨f, w, wr, wn, hw⟩ := exists_tensor_linePow n a
  obtain ⟨b, part'⟩ := part HT (n ⊕ Unit) n (.plus .x .x) f
  refine ⟨e.tens b, fun M h v vr vn ha hv => ?_⟩
  let X := sys M
  have ha' t : (e.eval (M.action t)).val *ᵥ v = hodgeChar (a,a) t • v := by
    rw [← MHS.eval_action]
    exact MHS.action_mulVec _ t ha
  obtain ⟨i,p,hi,-,hip⟩ := part' (X.sum (archTate ⊤)) X ((IsSystemRetract.id X).sum (tatePart h))
  have hb t : (b.eval (M.action t)).val *ᵥ (i *ᵥ w) =
      (gl1 ((archTate ⊤).T t)^a).val • (i *ᵥ w) := by
    change ((X.eval b).T t).val *ᵥ _ = _
    rw [mulVec_mulVec, ← hi.comm, ← mulVec_mulVec]
    change i *ᵥ (f.eval (glSum _)).val *ᵥ w = _
    rw [hw, mulVec_smul]
  have hr := vr.vecTensor (hi.rat.mulVec wr)
  have hn : i *ᵥ w ≠ 0 := fun h => wn (by simpa [mulVec_mulVec, hip] using congrArg (p *ᵥ ·) h)
  refine Test.vector_iff.mpr ⟨_, hr, vecTensor_ne_zero vn hn, fun g => ⟨?_, ?_⟩⟩
  · apply fixes_tensor_zSubgroupClosureOver _ hr
    rintro _ ⟨t, rfl⟩
    have tat : gl1 ((archTate ⊤).T t) = _ := archTate_tateAction _ t
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor, ha', hb, vecTensor_smul_left,
      map_smul, tat, hodgeChar_apply, ← mul_zpow, Units.val_zpow_eq_zpow_val,
      Units.val_inv_eq_inv_val, Units.val_mul, _root_.inv_zpow]
    exact smul_inv_smul₀ (zpow_ne_zero _ (mul_ne_zero t.1.ne_zero t.2.ne_zero)) _
  · intro hg
    rw [TensorExpr.eval_tens, glTens_val, kronecker_mulVec_vecTensor] at hg
    exact (hv g).mpr (mem_span_of_vecTensor_eq hg (gl_mulVec_ne_zero _ hn))

lemma combined (b : ℕ) (e : TensorExpr) :
    ∃ d, ∀ M : MHS n, Reach M b → LineTest M.mt e → Ballast M → Test.Vector M.mt d := by
  choose f hf using test n e
  let N := OAI.NumberTheory.Transcendence.Groups.TensorExpr.tensorLength e * b
  let s := Finset.Icc (-(N:ℤ)) N
  refine ⟨Test.combine (s.toList.map f), fun M m h t => ?_⟩
  obtain ⟨v₀,n₀,c,-⟩ := h
  let v := algebraMap ℚ ℂ ∘ v₀
  have rv : IsRationalPoint ℚ v := isRationalPoint_vecMap _
  have nv : v ≠ 0 := fun z => n₀ (funext fun i => (algebraMap ℚ ℂ).injective
    ((congrFun z i).trans (map_zero _).symm))
  have real : star v = v := rv Complex.conjAe.toRingEquiv (.rat _)
  have stable z : ((M.eval e).action z).val *ᵥ v ∈ ℂ ∙ v := by
    rw [MHS.eval_action]
    exact (c _).mp (subset_zSubgroupClosureOver ℚ _ (Set.mem_range_self z))
  obtain ⟨a,ha⟩ := MHS.line_real real stable
  have bd : a.natAbs ≤ N := bound m e nv ha
  refine Test.combine_spec ?_ (hf a M t v rv nv ha c)
  exact List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_Icc.mpr (by omega)))

variable {n}
open OAI.NumberTheory.Transcendence.PeriodRelations.Reconstruction.Line.Graph

lemma vector {G : Subgroup (GL n ℂ)} {e} (h : Test.Vector G e) : TensorTest G e := by
  obtain ⟨v,r,p,f⟩ := Test.vector_iff.mp h
  obtain ⟨v,rfl⟩ := isRationalPoint_vec_iff.mp r
  have hn : v ≠ 0 := by
    rintro rfl
    exact p (map_zero _)
  let d := TensorExpr.plus .one e
  let w : d.idx n → ℚ := Sum.elim (fun _ => 1) v
  have nz : w ≠ 0 := fun z => one_ne_zero (α := ℚ) (congrFun z (Sum.inl ()))
  have key {A : Type} [CommRing A] [Algebra ℚ A] (g : GL n A) (a : A) :
      a • bar w A = (d.eval g).val *ᵥ bar w A ↔
        a = 1 ∧ (e.eval g).val *ᵥ bar v A = bar v A := by
    have ew : bar w A = Sum.elim (fun _ => 1) (bar v A) := by
      ext (i|j)
      · exact map_one (algebraMap ℚ A)
      · rfl
    unfold d
    rw [ew, TensorExpr.eval_plus, glSum_val, fromBlocks_mulVec_sumElim_diag,
      TensorExpr.eval_one, Units.val_one, one_mulVec]
    constructor
    · intro ha
      have ea : a = 1 := by simpa using congrFun ha (Sum.inl ())
      subst a
      rw [one_smul] at ha
      exact ⟨rfl, funext fun j => congrFun ha.symm (Sum.inr j)⟩
    · rintro ⟨rfl,hg⟩
      rw [hg, one_smul]
  have c : Cuts d w w G := cuts nz nz (fun g => (f g).trans (by
    rw [Submodule.mem_span_singleton]
    change _ ↔ ∃ a, a • bar w ℂ = (d.eval g).val *ᵥ bar w ℂ
    simp only [key]
    exact ⟨fun h => ⟨_,rfl,h⟩, by rintro ⟨a,-,h⟩; exact h⟩))
  refine ⟨v,hn,f,fun {A} _ _ g => (c.points g).2.2.2.trans
    ⟨?_, fun h => ⟨1,(key g (1 : A)).mpr ⟨rfl,h⟩⟩⟩⟩
  rintro ⟨a,h⟩
  exact ((key g a.val).mp h).2

variable (n)

lemma fixed [RatGenMHS] (b : ℕ) :
    ∃ (d : ℕ) (e f : TensorExpr), ∀ M : MHS n, Reach M b →
      MarkedDegree M.mt ℚ d ∧ MarkedDegree M.mt ℂ d ∧
      LineTest M.mt e ∧ (Ballast M → TensorTest M.mt f) := by
  obtain ⟨e,d,h⟩ := Yard.uniform n b
  obtain ⟨f,g⟩ := combined n b e
  refine ⟨d,e,f,fun M m => ?_⟩
  obtain ⟨l,q,c⟩ := h M m
  exact ⟨q,c,l, fun t => vector (g M m l t)⟩

end Tow

public lemma MarkedDegree.mono {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)} {K : Type} [Field K] [Algebra K ℂ] {d e}
    (h : MarkedDegree G K d) (l : d ≤ e) : MarkedDegree G K e :=
  le_antisymm (Ideal.span_le.mpr (fun _ h => h.1))
    (h.ge.trans (Ideal.span_mono (fun _ h => ⟨h.1,h.2.trans l⟩)))

public theorem Sounding.of_prerequisites [RatGenMHS] : Sounding := by
  constructor
  · exact fun n _ _ b => Tow.fixed n b
  intro r b
  choose d e f h using fun m => Tow.fixed (Fin m) b
  let s := Finset.range (r+1)
  refine ⟨s.sup d, s.toList.map e ++ s.toList.map f, fun m mr M rM => ?_⟩
  have ms : m ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le mr)
  have ml := Finset.mem_toList.mpr ms
  obtain ⟨q,c,l,t⟩ := h m M rM
  exact ⟨q.mono (Finset.le_sup ms), c.mono (Finset.le_sup ms),
    ⟨e m,List.mem_append_left _ (List.mem_map_of_mem ml),l⟩,
    fun x => ⟨f m,List.mem_append_right _ (List.mem_map_of_mem ml),t x⟩⟩

end OAI.NumberTheory.Transcendence.GeometricPeriods
