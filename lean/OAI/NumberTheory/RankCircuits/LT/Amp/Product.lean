module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Ops
public import OAI.NumberTheory.RankCircuits.LT.Amp.Stone

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

lemma fiber_cont {F : X → Y → ℂ} (h : Continuous fun z : X × Y => F z.1 z.2)
    (x : X) : Continuous (F x) :=
  h.comp (continuous_const.prodMk continuous_id)

@[fun_prop] lemma continuous (B : Amp Y) {F : X → Y → ℂ}
    (h : Continuous fun z : X × Y => F z.1 z.2) :
    Continuous fun x => B (fun y => F x y) := by
  obtain ⟨c,t,ht,H⟩ := B.bounded
  have := isCompact_iff_compactSpace.mp ht
  let g : C(X, C(t,ℂ)) := ContinuousMap.curry
    ⟨_, h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun x => H.dist (fiber_cont h x) (fiber_cont h x₀) (r := dist (g x) (g x₀))
      dist_nonneg (fun y hy => ContinuousMap.dist_apply_le_dist
        (f := g x) (g := g x₀) (⟨y,hy⟩ : t))) ?_
  simpa using ((g.continuous.tendsto x₀).dist (tendsto_const_nhds (x := g x₀))).const_mul c

variable {B : Amp Y} {t : Set Y}

lemma prodAux (h : A.Bound C s) (h' : B.Bound C' t) :
    Estimate (fun f : X × Y → ℂ => A fun x => B fun y => f (x,y)) (C*C') (s ×ˢ t) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg,?_⟩
  intro f hf r hr b
  rw [mul_assoc]
  refine h.le (by fun_prop) (mul_nonneg h'.nonneg hr) (fun x hx => ?_)
  exact h'.le (by fun_prop) hr (fun y hy => b _ ⟨hx,hy⟩)

def prod (A : Amp X) (B : Amp Y) : Amp (X × Y) :=
  build (fun f => A fun x => B fun y => f (x,y)) (by
    constructor
    · intro f g hf hg
      rw [← eval_add A (by fun_prop) (by fun_prop)]
      exact congrArg A (funext fun x => B.eval_add (by fun_prop) (by fun_prop))
    · intro c f hf
      rw [← eval_left A _ (by fun_prop)]
      exact congrArg A (funext fun x => B.eval_left _ (by fun_prop))
    obtain ⟨_,_,hs,h⟩ := A.bounded
    obtain ⟨_,_,ht,h'⟩ := B.bounded
    exact ⟨_,_,hs.prod ht,prodAux h h'⟩)

lemma prod_apply (A : Amp X) (B : Amp Y) {f : X × Y → ℂ} (hf : Continuous f) :
    A.prod B f = A (fun x => B (fun y => f (x,y))) := by
  rw [prod,build_apply _ hf]

lemma Bound.prod (h : A.Bound C s) (h' : B.Bound C' t) :
    (A.prod B).Bound (C*C') (s ×ˢ t) := by
  refine ⟨mul_nonneg h.nonneg h'.nonneg,?_⟩
  intro f hf r hr b
  rw [prod_apply _ _ hf]
  exact (prodAux h h').le hf hr b

lemma Within.prod (h : A.Within s) (h' : B.Within t) :
    (A.prod B).Within (s ×ˢ t) := by
  intro f g hf hg e
  rw [prod_apply _ _ hf,prod_apply _ _ hg]
  exact h (by fun_prop) (by fun_prop) fun x hx =>
    h' (by fun_prop) (by fun_prop) fun y hy => e ⟨hx,hy⟩

lemma prod_apply_mul (A : Amp X) (B : Amp Y) {g : Y → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    A.prod B (fun z => f z.1 * g z.2) = A f * B g := by
  rw [prod_apply _ _ (by fun_prop)]
  simp_rw [eval_left _ _ hg]
  exact eval_right _ _ hf

lemma ext_prod {U V : Amp (X × Y)}
    (h : ∀ (f : X → ℂ) (g : Y → ℂ), Continuous f → Continuous g →
      U (fun z => f z.1 * g z.2) = V (fun z => f z.1 * g z.2)) :
    U = V := by
  have T : Tests (fun F : X × Y → ℂ =>
      ∃ (f : X → ℂ) (g : Y → ℂ), Continuous f ∧ Continuous g ∧
        F = fun z => f z.1 * g z.2) := by
    constructor
    · rintro _ ⟨_,_,_,_,rfl⟩; fun_prop
    · exact ⟨_,_,continuous_const,continuous_const,funext fun _ => (mul_one 1).symm⟩
    · rintro _ _ ⟨_,_,hf,hg,rfl⟩ ⟨_,_,hf',hg',rfl⟩
      exact ⟨_,_,hf.mul hf',hg.mul hg',funext fun _ => mul_mul_mul_comm ..⟩
    · rintro _ ⟨_,_,hf,hg,rfl⟩
      exact ⟨_,_,hf.star,hg.star,funext fun _ => star_mul' ..⟩
  ext F hF
  refine T.eval_eq ?_ hF ?_
  · rintro _ ⟨_,_,hf,hg,rfl⟩; exact h _ _ hf hg
  rintro ⟨x,y⟩ ⟨x',y'⟩ e
  trans F (x',y)
  · simpa using e _ ⟨fun x => F (x,y),fun _ => 1,by fun_prop,continuous_const,rfl⟩
  · simpa using e _ ⟨fun _ => 1,fun y => F (x',y),continuous_const,by fun_prop,rfl⟩

lemma prod_swap (A : Amp X) (B : Amp Y) : (A.prod B).push Prod.swap = B.prod A := by
  apply ext_prod
  intro f g hf hg
  rw [prod_apply_mul _ _ hf hg,push_apply _ (by fun_prop) (by fun_prop), mul_comm,
    ←prod_apply_mul _ _ hg hf]
  exact congrArg _ (funext fun z => mul_comm _ _)

lemma swap (A : Amp X) (B : Amp Y) {F : X → Y → ℂ}
    (h : Continuous fun z : X × Y => F z.1 z.2) :
    A (fun x => B (fun y => F x y)) = B (fun y => A (fun x => F x y)) := by
  refine (A.prod_apply B h).symm.trans ?_
  rw [← prod_swap, push_apply _ (by fun_prop) h]
  exact B.prod_apply A (h.comp (by fun_prop : Continuous Prod.swap))

def prodBilin : Amp X →ₗ[ℂ] Amp Y →ₗ[ℂ] Amp (X × Y) :=
  LinearMap.mk₂ ℂ prod
    (by
      intro A A' B
      apply ext_prod; intro f g hf hg
      simp only [add_apply,prod_apply_mul _ _ hf hg,add_mul])
    (by
      intro c A B
      apply ext_prod; intro f g hf hg
      simp only [smul_apply,prod_apply_mul _ _ hf hg,mul_assoc])
    (by
      intro A B B'
      apply ext_prod; intro f g hf hg
      simp only [add_apply,prod_apply_mul _ _ hf hg,mul_add])
    (by
      intro c A B
      apply ext_prod; intro f g hf hg
      simp only [smul_apply,prod_apply_mul _ _ hf hg,mul_left_comm _ c])

@[simp] lemma prodBilin_apply (A : Amp X) (B : Amp Y) : prodBilin A B = A.prod B := rfl

@[simp] lemma zero_prod (B : Amp Y) :
    (0 : Amp X).prod B = 0 :=
  map_zero (prodBilin.flip B : Amp X →ₗ[ℂ] _)

lemma add_prod (A A' : Amp X) (B : Amp Y) :
    (A + A').prod B = A.prod B + A'.prod B :=
  map_add (prodBilin.flip B) A A'

lemma smul_prod (c : ℂ) (A : Amp X) (B : Amp Y) :
    (c • A).prod B = c • A.prod B :=
  map_smul (prodBilin.flip B) c A

lemma neg_prod (A : Amp X) (B : Amp Y) :
    (-A).prod B = -A.prod B :=
  map_neg (prodBilin.flip B) A

lemma sub_prod (A A' : Amp X) (B : Amp Y) :
    (A - A').prod B = A.prod B - A'.prod B :=
  map_sub (prodBilin.flip B) A A'

@[simp] lemma prod_zero (A : Amp X) :
    A.prod (0 : Amp Y) = 0 :=
  map_zero (prodBilin A : Amp Y →ₗ[ℂ] _)

lemma prod_add (A : Amp X) (B B' : Amp Y) :
    A.prod (B + B') = A.prod B + A.prod B' :=
  map_add (prodBilin A) B B'

lemma prod_smul (c : ℂ) (A : Amp X) (B : Amp Y) :
    A.prod (c • B) = c • A.prod B :=
  map_smul (prodBilin A) c B

lemma prod_neg (A : Amp X) (B : Amp Y) :
    A.prod (-B) = -A.prod B :=
  map_neg (prodBilin A) B

lemma prod_sub (A : Amp X) (B B' : Amp Y) :
    A.prod (B - B') = A.prod B - A.prod B' :=
  map_sub (prodBilin A) B B'

lemma prod_point (A : Amp X) (y : Y) :
    A.prod (point y) = A.push (fun x => (x,y)) := by
  ext f hf
  rw [prod_apply _ _ hf,push_apply _ (by fun_prop) hf]
  exact congrArg _ (funext fun x => point_apply _ (by fun_prop))

lemma point_prod (x : X) (B : Amp Y) :
    (point x).prod B = B.push (fun y => (x,y)) := by
  ext f hf
  rw [prod_apply _ _ hf,push_apply _ (by fun_prop) hf, point_apply _ (by fun_prop)]

lemma point_prod_point (x : X) (y : Y) :
    (point x).prod (point y) = point (x,y) := by
  rw [point_prod,push_point (by fun_prop)]

lemma prod_push {W : Type*} [TopologicalSpace W]
    (A : Amp X) (B : Amp Y) {p : X → Z} {q : Y → W}
    (hp : Continuous p) (hq : Continuous q) :
    (A.push p).prod (B.push q) = (A.prod B).push (fun z => (p z.1,q z.2)) := by
  apply ext_prod; intro f g hf hg
  rw [prod_apply_mul _ _ hf hg, push_apply _ hp hf,push_apply _ hq hg,
    push_apply _ (by fun_prop) (by fun_prop)]
  exact (prod_apply_mul _ _ (hf.comp hp) (hg.comp hq)).symm

end OAI.NumberTheory.RankCircuits.LT.Amp
