module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Round

/-!
# Products with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace TwistBy

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Simultaneous substitution is bilinear. -/
def mapLinear : (E →L[ℂ] F) →ₗ[ℂ] (X →ₗ[ℂ] Y) →ₗ[ℂ] TwistBy E X →ₗ[ℂ] TwistBy F Y where
  toFun e :=
    { toFun := map e
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

variable [FiniteDimensional ℂ E]

def lift (f : E →ₗ[ℂ] X →ₗ[ℂ] Y) : TwistBy E X →ₗ[ℂ] Y :=
  let b := Module.finBasis ℂ E
  ∑ i, f (b i) ∘ₗ LinearMap.applyₗ (PTensor.coeff b i)

lemma lift_single (f : E →ₗ[ℂ] X →ₗ[ℂ] Y) (e x) : lift f (single e x) = f e x := by
  let b := Module.finBasis ℂ E
  calc
    _ = f (∑ i, b.repr e i • b i) x := by
      simp [lift,b,-Module.Basis.sum_repr,PTensor.coeff_apply]
    _ = _ := by rw [b.sum_repr]

variable (u : E →L[ℂ] F →L[ℂ] G) (m : X →ₗ[ℂ] Y →ₗ[ℂ] Z)

/-- Combining coefficient pairing and a bilinear operation. -/
def pair : TwistBy E X →ₗ[ℂ] TwistBy F Y →ₗ[ℂ] TwistBy G Z :=
  lift (mapLinear.compl₁₂ u.toLinearMap m)

lemma pair_single (e x) : pair u m (single e x) = map (u e) (m x) :=
  lift_single _ e x

variable {X' Y' Z' : Type*} [AddCommGroup X'] [Module ℂ X']
  [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup Z'] [Module ℂ Z']

lemma map_pair (a : E →L[ℂ] E) (b : F →L[ℂ] F) (c : G →L[ℂ] G)
    (f : X →ₗ[ℂ] X') (g : Y →ₗ[ℂ] Y') (h : Z →ₗ[ℂ] Z')
    (n : X' →ₗ[ℂ] Y' →ₗ[ℂ] Z')
    (s : ∀ e v, c (u e v) = u (a e) (b v))
    (t : ∀ x y, h (m x y) = n (f x) (g y))
    (x y) :
    map c h (pair u m x y) = pair u n (map a f x) (map b g y) := by
  induction x using TwistBy.induction with
  | single e x =>
    rw [pair_single,map_single,pair_single]
    have s' : c.comp (u e) = (u (a e)).comp b := ContinuousLinearMap.ext (s e)
    have t' : h.comp (m x) = (n (f x)).comp g := LinearMap.ext (t x)
    simp only [← LinearMap.comp_apply (map ..), ← map_comp,s',t']
  | add _ _ h k => simp only [map_add,LinearMap.add_apply,h,k]

lemma post_pair (f : X →ₗ[ℂ] X') (g : Y →ₗ[ℂ] Y') (h : Z →ₗ[ℂ] Z')
    (n : X' →ₗ[ℂ] Y' →ₗ[ℂ] Z')
    (t : ∀ x y, h (m x y) = n (f x) (g y))
    (x y) :
    post h (pair u m x y) = pair u n (post f x) (post g y) :=
  map_pair _ _ _ _ _ _ _ _ _ (fun _ _ => rfl) t x y

lemma derive_pair (a b : X →ₗ[ℂ] X) (c : Y →ₗ[ℂ] Y) (d : Z →ₗ[ℂ] Z)
    (t : ∀ x y, d (m x y) = m (a x) y + m (b x) (c y)) (x y) :
    post d (pair u m x y) = pair u m (post a x) y + pair u m (post b x) (post c y) := by
  induction x using TwistBy.induction with
  | single e x =>
    simp only [post_single,pair_single]
    exact LinearMap.ext fun _ => t x _
  | add _ _ h k =>
    simp only [map_add,LinearMap.add_apply,h,k]
    exact add_add_add_comm ..

end TwistBy

variable {Γ : Type} [Group Γ]

open HeckeLFunctions

/-- Compatibility of a pairing on three twists with the group action. -/
def HeckeLFunctions.Twist.Product (E F G : Twist Γ) (u : E →L[ℂ] F →L[ℂ] G) : Prop :=
  ∀ g x y, G.act g (u x y) = u (E.act g x) (F.act g y)

namespace Hyper.Tag

open CategoryTheory
open scoped TensorProduct

variable {C : Type 1} [SmallCategory C] (τ : Tag Γ C) (V : CDGA ℂ C)
  {E F G : Twist Γ} {u} (h : Twist.Product E F G u)

/-- Product with coefficients. -/
def mu : Cycle ((τ.coeff E V.coeff).tensor (τ.coeff F V.coeff)) (τ.coeff G V.coeff) 0 :=
  Cycle.ofTensor (fun _ => TensorProduct.lift (TwistBy.pair u (LinearMap.mul ℂ _)))
    (fun v _ _ => by
      rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact TwistBy.map_pair u _ (E.act (τ.tag v)) (F.act (τ.tag v)) _
        (V.coeff.res v) (V.coeff.res v) _ _ (h _) (map_mul (V.res v)) ..)
    (fun X t _ _ => by
      rw [zpow_zero,one_smul,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact TwistBy.post_pair u _ _ _ _ _ ((V.str X).mult t) ..)
    (fun X _ _ => by
      rw [TensorProduct.lift.tmul,TensorProduct.lift.tmul,TensorProduct.lift.tmul]
      exact TwistBy.derive_pair u _ _ _ _ _ (V.str X).leibniz ..)

lemma mu_tmul (X x y) :
    (τ.mu V h).app X (x ⊗ₜ y) = TwistBy.pair u (LinearMap.mul ℂ _) x y :=
  TensorProduct.lift.tmul' ..

end Hyper.Tag

namespace TwistBy

open PTensor

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

lemma twistEquiv_tmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (e x) :
    twistEquiv E X (e ⊗πₜ[ℂ] x) = single e x :=
  LinearMap.ext fun _ => leftSlice_tmul ..

lemma twistEquiv_prod (A : Arena) (u : E →L[ℂ] F →L[ℂ] G) (x y) :
    twistEquiv G A (A.prodTwist u x y) =
      pair u (LinearMap.mul ℂ A) (twistEquiv E A x) (twistEquiv F A y) := by
  induction x using leftInduction with
  | add _ _ h k => simp only [map_add,add_apply,LinearMap.add_apply,h,k]
  | tmul =>
    induction y using leftInduction with
    | add _ _ h k => simp only [map_add,h,k]
    | tmul =>
      rw [A.prodTwist_tmul,twistEquiv_tmul,twistEquiv_tmul,twistEquiv_tmul,
        pair_single,map_single]
      rfl

end TwistBy

namespace HeckeLFunctions.Round

variable (R : Round Γ) {E F G : Twist Γ} {u} (h : Twist.Product E F G u)
  {i j : ℤ}

include h in
lemma prod_fixed {x y} (hx : x ∈ R.fixed E) (hy : y ∈ R.fixed F) :
    R.ring.prodTwist u x y ∈ R.fixed G := by
  intro g
  calc
    _ = R.ring.prodTwist u (R.act E g x) (R.act F g y) :=
      R.ring.prodTwist_natural _ _ (R.pull g) _ _ _ (h g) x y
    _ = _ := by rw [hx g,hy g]

/-- Product on invariant pieces. -/
def prod (x : R.piece E i) (y : R.piece F j) : R.piece G (i+j) :=
  ⟨_,R.ring.prodTwist_homog u x.prop.1 y.prop.1,R.prod_fixed h x.prop.2 y.prop.2⟩

lemma prod_val (x : R.piece E i) (y : R.piece F j) :
    (R.prod h x y).val = R.ring.prodTwist u x.val y.val := rfl

lemma samePiece_prod {S : Round Γ} (f : R.ring.Hom S.ring) (a : R.Along S id f.L)
    (x : R.piece E i) (y : R.piece F j) :
    samePiece G a _ (R.prod h x y) =
      S.prod h (samePiece E a i x) (samePiece F a j y) :=
  Subtype.ext (R.ring.prodTwist_natural u u f (.id _ _) (.id _ _) (.id _ _)
    (fun _ _ => rfl) x.val y.val)

open FundamentalCurve.Sites Hyper CategoryTheory

variable {k : Type} [Field k] {D : Display k} {r : Deck D Γ}
  (V : CDGA ℂ r.quot.Test) {a : Internal V.coeff} {v : a.Upper}
  (w : R.Key v)
open scoped TensorProduct

lemma Key.secE_prod (m : ∀ X x y, w.sec X (x*y) = w.sec X x * w.sec X y)
    (X) (x : R.piece E i) (y : R.piece F j) :
    w.secE G X (R.prod h x y).val =
      (r.tags.mu V h).app X (w.secE E X x.val ⊗ₜ w.secE F X y.val) := by
  rw [prod_val,Tag.mu_tmul]
  change TwistBy.post (w.sec X) (TwistBy.twistEquiv _ _ _) = _
  rw [TwistBy.twistEquiv_prod]
  exact TwistBy.post_pair u _ (w.sec X) (w.sec X) _ _ (m X) ..

end HeckeLFunctions.Round

end OAI.NumberTheory.Langlands
