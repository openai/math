module

public import OAI.NumberTheory.Langlands.FRep.Class.ClassDefs
public import OAI.NumberTheory.Langlands.WD.Class.WDClassIndDefs
public import OAI.NumberTheory.Langlands.WD.Class
public import OAI.NumberTheory.Langlands.WD.Class.MapClassDefs
public import OAI.NumberTheory.Langlands.WD.WDIndBasic
import OAI.NumberTheory.Langlands.FRep.InductionScalar
import OAI.NumberTheory.Langlands.WD.MapBasic

/-!
# WD class induction, scalar extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD
open scoped _root_.OAI.GroupTheory.Langlands

open Function WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (D D' : WD k W) (E : WD k W')
  (f : W →* W') [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

theorem map_ind {l : Type} [Field l] [CharZero l] (σ : k →+* l) (hi : Injective f) :
    ((D.ind f hf ho).map σ).Iso ((D.map σ).ind f hf ho) := by
  let e : ((D.ind f hf ho).map σ).r.Equiv ((D.map σ).r.ind f) :=
    D.r.mapIndEquiv σ hi
  have he (x : D.ind f hf ho) :
      (D.map σ).r.indEval f 1 (e ((D.ind f hf ho).toMap σ x)) =
        D.toMap σ (D.r.indEval f 1 x) := D.r.indEval_toMap σ hi x 1
  refine ⟨⟨e, (D.map σ).map_N_ind _ f hf ho e.toIntertwiningMap ?_⟩⟩
  change ∀ x, (D.map σ).r.indEval f 1 (e _) = (D.map σ).N ((D.map σ).r.indEval f 1 (e x))
  intro x
  refine ((D.ind f hf ho).isBC_toMap σ).inductionOn x ?_ ?_ ?_
  · intro y
    rw [N_toMap, he, he, N_toMap, indEval_N_ind, deg_one, zpow_zero, one_smul]
  · intros; simp only [map_add, *]
  · intros; simp only [map_smul, *]

theorem baseChange_ind (l : Type) [Field l] [CharZero l] [Algebra k l] (hi : Injective f) :
    ((D.ind f hf ho).baseChange l).Iso ((D.baseChange l).ind f hf ho) := by
  simpa only [map_algebraMap] using D.map_ind f hf ho (algebraMap k l) hi

@[simp] theorem cl_ind : (D.ind f hf ho).cl = D.cl.ind f hf ho :=
  (D.out_cl.symm.ind f hf ho).cl

namespace Class

variable (x y : Class k W)

@[simp] theorem ind_zero : (0 : Class k W).ind f hf ho = 0 := by
  simpa using (WD.ind_zero (k := k) f hf ho).cl

@[simp] theorem ind_add : (x + y).ind f hf ho = x.ind f hf ho + y.ind f hf ho := by
  simpa using (x.out.ind_prod y.out f hf ho).cl

/-- The additive map for `ind`. -/
def indHom : Class k W →+ Class k W' where
  toFun x := x.ind f hf ho
  map_zero' := ind_zero ..
  map_add' _ _ := ind_add ..

@[simp] theorem indHom_apply (x : Class k W) : (indHom f hf ho) x = x.ind f hf ho := rfl

@[simp] theorem ind_sum {ι : Type*} (s : Finset ι) (p : ι → Class k W) :
    (∑ i ∈ s, p i).ind f hf ho = ∑ i ∈ s, (p i).ind f hf ho :=
  map_sum (indHom f hf ho) p s

@[simp] theorem ind_multiset_sum (s : Multiset (Class k W)) :
    s.sum.ind f hf ho = (s.map (·.ind f hf ho)).sum :=
  map_multiset_sum (indHom f hf ho) s

@[simp] theorem ind_nsmul (n : ℕ) (x : Class k W) :
    (n • x).ind f hf ho = n • x.ind f hf ho :=
  map_nsmul (indHom f hf ho) n x

theorem mul_ind (y' : Class k W') :
    y' * x.ind f hf ho = (y'.comp f hf * x).ind f hf ho := by
  simpa using (x.out.tensor_ind y'.out f hf ho).cl

theorem ind_mul (y' : Class k W') :
    x.ind f hf ho * y' = (x * y'.comp f hf).ind f hf ho := by
  rw [mul_comm, mul_ind, mul_comm]

theorem ind_comp (y' : Class k W') :
    (y'.comp f hf).ind f hf ho = y' * (1 : Class k W).ind f hf ho := by
  rw [mul_ind, mul_one]

theorem ind_trans
    {W'' : Type} [Group W''] [TopologicalSpace W''] [WeilDegree W'']
    (g : W' →* W'') [g.range.FiniteIndex] (hg : Compatible g) (hg' : IsOpenMap g) :
    (x.ind f hf ho).ind g hg hg' =
      x.ind (g.comp f) (hg.comp hf) (hg'.comp ho) := by
  simpa using (x.out.ind_trans f hf ho g hg hg').cl

theorem map_ind {l : Type} [Field l] [CharZero l] (σ : k →+* l) (hi : Injective f) :
    (x.ind f hf ho).map σ = (x.map σ).ind f hf ho :=
  (((x.out.ind f hf ho).out_cl.map σ).cl.trans (x.out.map_ind f hf ho σ hi).cl).trans
    (cl_ind ..)

theorem baseChange_ind (l : Type) [Field l] [CharZero l] [Algebra k l] (hi : Injective f) :
    (x.ind f hf ho).baseChange l = (x.baseChange l).ind f hf ho :=
  (((x.out.ind f hf ho).out_cl.baseChange l).cl.trans (x.out.baseChange_ind f hf ho l hi).cl).trans
    (cl_ind ..)

theorem r_ind : (x.ind f hf ho).r = x.r.ind f :=
  (r_cl (x.out.ind f hf ho)).trans ((x.out.r.out_cl.symm.ind f).cl)

end Class
end OAI.NumberTheory.Langlands.WD
