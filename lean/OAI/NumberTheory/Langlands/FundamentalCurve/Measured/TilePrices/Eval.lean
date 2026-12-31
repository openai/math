module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Fund
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Evaluating expressions

Tiny expressions give small evaluations. For pages of small data this
uses the number-of-sets bound as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile}

open Forms Sites Filter Topology
open scoped TensorProduct

namespace TilePrices

variable [Points k] [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction]
  (T : TilePrices A) {d : Deco B} {f : B ⟶ A.F s}
  {c : Deco C} {g : C ⟶ A.F t} {i : B ⟶ C}

lemma act_real_norm (a : Reals B) : ‖T.act f (toComplex a)‖ ≤ ‖a‖ := by
  apply (NonUnitalStarAlgHom.norm_apply_le (T.act f) (toComplex a)).trans
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  change ‖(a x : ℂ)‖ ≤ _
  rw [Complex.norm_real]
  exact a.norm_coe_le_norm _

/-- Evaluation on expressions. -/
def eval (hf : Wide d f) : Expr d →ₗ[ℚ] T.H s :=
  TensorProduct.lift <| AddMonoidHom.toRatLinearMap {
    toFun a := ((T.act f (toComplex a)).toLinearMap.restrictScalars ℚ).comp (T.symbol hf)
    map_zero' := by
      rw [show toComplex (0 : Reals B) = 0 from ContinuousMap.ext fun _ => Complex.ofReal_zero,
        map_zero]
      rfl
    map_add' a b := by
      rw [show toComplex (a+b) = toComplex a + toComplex b from
        ContinuousMap.ext fun _ => Complex.ofReal_add ..,map_add]
      rfl }

lemma eval_tmul (hf : Wide d f) (a x) :
    T.eval hf (a ⊗ₜ[ℚ] x) = T.act f (toComplex a) (T.symbol hf x) := rfl

lemma eval_one (hf : Wide d f) (x) : T.eval hf (1 ⊗ₜ[ℚ] x) = T.symbol hf x := by
  rw [T.eval_tmul,show toComplex (1 : Reals B) = 1 from
    ContinuousMap.ext fun _ => Complex.ofReal_one, map_one]
  rfl

lemma eval_i (hf : Wide d f) (x) :
    T.eval hf (Expr.i x) = Complex.I • T.eval hf x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,smul_add]
  | tmul => rw [Expr.i_tmul,eval_tmul,eval_tmul,symbol_i,map_smul]

lemma eval_smul (hf : Wide d f) (a : Reals B) (x) :
    T.eval hf (a • x) = T.act f (toComplex a) (T.eval hf x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [smul_add,map_add,hx,hy,map_add,map_add]
  | tmul b x =>
    rw [TensorProduct.smul_tmul',smul_eq_mul,eval_tmul,eval_tmul,
      show toComplex (a*b) = toComplex a * toComplex b from
        ContinuousMap.ext fun _ => Complex.ofReal_mul .., map_mul]
    rfl

lemma res_eval (hf : Wide d f) (h : t ≤ s) (hi : d.Hom c i) (hg : Wide c g)
    (sq : i ≫ g = f ≫ A.res h) (x) :
    T.res h (T.eval hf x) = T.eval hg (Expr.map hi x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul =>
    rw [eval_tmul,Expr.map_tmul,eval_tmul,res_act, T.res_symbol hf h hi hg sq, ← sq,act_comp]; rfl

lemma res_eval_self (hf : Wide d f) (h : t ≤ s) (x) :
    T.res h (T.eval hf x) = T.eval (hf.res h) x := by
  rw [T.res_eval hf h d.hom_id (hf.res h) (by rw [Category.id_comp]),Expr.map_id]

lemma map_eval (hf : Wide d f) (hi : d.Hom c i)
    {g : C ⟶ A.F s} (hg : Wide c g) (sq : i ≫ g = f) (x) :
    T.eval hf x = T.eval hg (Expr.map hi x) := by
  rw [← T.res_eval hf le_rfl hi hg (by rwa [A.id,Category.comp_id]),res_id]

variable {T} {b : Budget B} {M : ℝ}

omit [RatPSD.StepAction] in
private lemma short {E H : Type} [AddCommMonoid E] [SeminormedAddCommGroup H]
    {p : E → Prop} {n : ℕ} {x : E} (hx : Short p n x) (e : E →+ H)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ x, p x → ‖e x‖ ≤ c) :
    ‖e x‖ ≤ n*c := by
  induction hx with
  | zero => rw [map_zero,norm_zero]; positivity
  | of h => rw [Nat.cast_one,one_mul]; exact hp _ h
  | add _ _ hx hy =>
    rw [map_add,Nat.cast_add,add_mul]; exact (norm_add_le ..).trans (add_le_add hx hy)

lemma Fund.tiny (hM : 0 ≤ M) (hb : T.Fund f b M)
    (h : t ≤ s) (hg : Wide c g) (sq : i ≫ g = f ≫ A.res h)
    {N x r} (hx : b.Tiny i N x r) :
    ‖T.eval hg x‖ ≤ N * (N * (M * |r|)) := by
  apply short hx (T.eval hg).toAddMonoidHom (by positivity)
  rintro _ ⟨a,y,ha,hy,rfl⟩
  change ‖T.eval hg _‖ ≤ _
  rw [eval_tmul]
  apply (ContinuousLinearMap.le_opNorm ..).trans
  exact mul_le_mul ((T.act_real_norm _).trans ha)
    ((hb.tail h hg sq hy).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM))
    (norm_nonneg _) (Nat.cast_nonneg _)

lemma page_bound (hf : Wide d f) (hM : 0 ≤ M) (hb : T.Fund f b M)
    {N : ℕ} {r : ℝ} (p : Page d b N r) (v : T.H s)
    (hv : ∀ i t (h : t ≤ s) (g : away B (p.x i) ⟶ A.F t)
      (sq : toAway _ (p.x i) ≫ g = f ≫ A.res h),
      T.res h v = T.eval ((hf.res h).away sq) (p.e i)) :
    ‖v‖ ≤ N^3 * M * |r| := by
  rw [show (N : ℝ)^3 * M * |r| = N * (N * (N * (M * |r|))) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr p.card) (by positivity))
  rw [← T.res_id v]
  apply A.subadd_cover (fun _ h => ‖T.res h v‖) _ _ f p.x p.span
  · intro i t h hu
    obtain ⟨g,sq⟩ := (principal_toAway B _).exists_lift _ hu
    rw [hv i _ h g sq]
    exact hb.tiny hM h _ sq (p.tiny i)
  · rw [Subsingleton.elim (T.res _ v : T.H ⊥) 0,norm_zero]
  · intro t l r h d
    rw [← T.res_res h d.left,← T.res_res h d.right]
    exact T.norm_add_bound d _

lemma pages (hf : Wide d f) (hb : b.Valid d)
    {N : ℕ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (p : (n : ℕ) → Page d b N (r n)) (v : ℕ → T.H s)
    (hv : ∀ n i t (h : t ≤ s) (g : away B ((p n).x i) ⟶ A.F t)
      (sq : toAway _ ((p n).x i) ≫ g = f ≫ A.res h),
      T.res h (v n) = T.eval ((hf.res h).away sq) ((p n).e i)) :
    Tendsto v atTop (𝓝 0) := by
  obtain ⟨M,hM,h⟩ := T.fund hf hb
  refine squeeze_zero_norm (fun n => page_bound hf hM.le h (p n) (v n) (hv n)) ?_
  simpa using hr.abs.const_mul (N^3 * M)

end TilePrices
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
