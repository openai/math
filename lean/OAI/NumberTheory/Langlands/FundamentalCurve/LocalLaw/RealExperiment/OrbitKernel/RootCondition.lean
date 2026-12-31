module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealExperiment.OrbitKernel

/-!
# Conditioning on an anchor

A continuous array test centered against every anchor test must have
nonnegative realization for any prescribed anchor states. Enlarging
anchors removes ambiguity up to a global gauge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
  [BallGeometry D] [AtInfinity D]

namespace RealExperiment.OrbitKernel

variable {E : RealExperiment D} {G : Type} [Group G] [TopologicalSpace G]
variable (O : E.OrbitKernel G)
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

def record {Z : Type} (x : Z → G) (i j : Z) := O.k (x i) (x j)

lemma record_cont {Z : Type} : Continuous (O.record (Z:=Z)) :=
  continuous_pi fun i => continuous_pi fun j =>
    O.continuous.comp (show Continuous (fun a : Z → G => (a i,a j)) from
      (continuous_apply i).prodMk (continuous_apply j))

lemma record_gauge {Z : Type} (a : G) (x : Z → G) :
    O.record (fun i => a * x i) = O.record x :=
  funext fun _ => funext fun _ => O.gauge ..

lemma k_dup {x y z w} (h₁ : O.k x z 1 = 0) (h₂ : O.k y w 1 = 0) :
    O.k x y = O.k z w := by
  obtain ⟨u,e⟩ := O.exact_kernel.to_trial ![x,y,z,w]
  have a : E.fare u 0 2 1 = 0 := (congrFun (e 0 2).symm 1).trans h₁
  have b : E.fare u 1 3 1 = 0 := (congrFun (e 1 3).symm 1).trans h₂
  exact (e 0 1).trans ((E.fare_dup u _ _ _ _ a b).trans (e 2 3).symm)

lemma k_self (x) : O.k x x 1 = 0 := by
  obtain ⟨u,e⟩ := O.exact_kernel.to_trial (fun _ : Unit => x)
  exact (congrFun (e () ()) 1).trans (E.fare_self ..)

lemma record_dup {Z : Type} (x y : Z → G) (h : ∀ i, O.k (x i) (y i) 1 = 0) :
    O.record x = O.record y :=
  funext fun i => funext fun j => O.k_dup (h i) (h j)

private lemma conditioned_support (X : Ensemble) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {p : X.space → Y} (cp : Continuous p)
    {f : X.space → ℝ} (cf : Continuous f)
    (h : ∀ W, Continuous W → (∀ x y, p x = p y → W x = W y) →
       X.mean.expect (fun x => W x * f x) = 0)
    {y} (hy : y ∈ range p) : ∃ x, p x = y ∧ 0 ≤ f x := by
  by_contra! no
  let q := rangeFactorization p
  have cq : Continuous q := cp.subtype_mk _
  have := isCompact_iff_compactSpace.mp (isCompact_range cp)
  obtain ⟨W,z,l,b⟩ := exists_continuous_zero_one_of_isClosed
    (cq.isClosedMap _ (isClosed_le (continuous_const (y:=0)) cf))
    (show IsClosed ({⟨y,hy⟩} : Set (range p)) from isClosed_singleton)
    (disjoint_singleton_right.mpr (by
      rintro ⟨x,hx,e⟩
      exact (no x (congrArg Subtype.val e)).not_ge hx))
  have lt : X.mean.expect (fun x => W (q x) * f x) < X.mean.expect (fun _ => 0) := by
    refine X.full.strictMono ((W.continuous.comp cq).mul cf) continuous_const
      (fun x => ?_) ?_
    · by_cases g : 0 ≤ f x
      · rw [show W (q x) = 0 from z ⟨x,g,rfl⟩, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (b _).1 (le_of_not_ge g)
    · obtain ⟨x,e⟩ := hy
      exact ⟨x,mul_neg_of_pos_of_neg (by
        rw [show W (q x) = 1 from l (show q x = _ from Subtype.ext e)]
        exact zero_lt_one) (no x e)⟩
  rw [h (fun x => W (q x)) (W.continuous.comp cq)
    (fun x y e => congrArg W (Subtype.ext e)),Mean.expect_const] at lt
  exact lt.false

abbrev Rec (D L : Type) := L → L → D → ℝ

def extract {D A B : Type} (e : A → B) (x : Rec D B) : Rec D A :=
  fun i j => x (e i) (e j)

lemma extract_cont {D A B : Type} (e : A → B) : Continuous (extract (D:=D) e) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (e j)).comp (continuous_apply (e i))

variable (E)

/-- Centered even with extra anchors. -/
def Centered {I J : Type} [Finite I] (F : Rec D (J ⊕ I) → ℝ) : Prop :=
  ∀ {A : Type} [Finite A] (e : J → A)
    (W : (E.trial (A ⊕ I)).space → ℝ),
    Continuous W →
    (∀ u v, extract Sum.inl (E.fare u) = extract Sum.inl (E.fare v) → W u = W v) →
    (E.trial (A ⊕ I)).mean.expect (fun u =>
      W u * F (extract (Sum.map e id) (E.fare u))) = 0

variable {E}
variable {F : Rec D (J ⊕ I) → ℝ}

omit [Finite J] in
lemma finite_extend (cf : Continuous F) (hf : Centered E F)
    (e : J → K) (x : K → G) :
    ∃ y : K ⊕ I → G, O.record (y ∘ Sum.inl) = O.record x ∧
      0 ≤ F (extract (Sum.map e id) (O.record y)) := by
  have c : Continuous (E.fare (I:=K ⊕ I)) := continuous_pi fun _ =>
    continuous_pi fun _ => continuous_pi fun _ => E.fare_at ..
  have m : O.record x ∈ range (extract Sum.inl ∘ E.fare (I:=K ⊕ I)) := by
    obtain ⟨u,h⟩ := O.exact_kernel.to_trial (Sum.elim x (fun _ : I => 1))
    exact ⟨u,funext fun _ => funext fun _ => (h ..).symm⟩
  obtain ⟨u,h,b⟩ := conditioned_support (E.trial _).toEnsemble
    ((extract_cont Sum.inl).comp c)
    (cf.comp ((extract_cont (Sum.map e id)).comp c)) (hf e) m
  obtain ⟨y,r⟩ := O.exact_kernel.of_trial u
  have ry : O.record y = E.fare u := funext fun i => funext (r i)
  exact ⟨y,(congrArg (extract Sum.inl) ry).trans h, by rw [ry]; exact b⟩
variable [CompactSpace G]

lemma global_extend (cf : Continuous F) (hf : Centered E F)
    {A : Type} (e : J → A) (x : A → G) :
    ∃ y : A ⊕ I → G, O.record (y ∘ Sum.inl) = O.record x ∧
      0 ≤ F (extract (Sum.map e id) (O.record y)) := by
  classical
  have small (s : Finset A) :
      ∃ y : A ⊕ I → G, (∀ i ∈ s, ∀ j ∈ s,
        O.record y (.inl i) (.inl j) = O.record x i j) ∧
        0 ≤ F (extract (Sum.map e id) (O.record y)) := by
    let K : Set A := s ∪ range e
    have := (s.finite_toSet.union (finite_range e)).to_subtype
    let a (j) : K := ⟨e j,Or.inr ⟨j,rfl⟩⟩
    obtain ⟨z,r,b⟩ := O.finite_extend cf hf a (x ∘ Subtype.val)
    let g (t) := if h : t ∈ K then z (.inl ⟨t,h⟩) else 1
    let y := Sum.elim g (z ∘ Sum.inr)
    have m (i) (h : i ∈ K) : y (.inl i) = z (.inl ⟨i,h⟩) := dite_eq_left h
    have v (i) : y (Sum.map e id i) = z (Sum.map a id i) := by
      cases i
      · exact m _ (Or.inr ⟨_,rfl⟩)
      · rfl
    refine ⟨y,fun i hi j hj => ?_,?_⟩
    · rw [record,m i (.inl hi),m j (.inl hj)]
      exact congrFun (congrFun r ⟨i,Or.inl hi⟩) ⟨j,Or.inl hj⟩
    · have eq : extract (Sum.map e id) (O.record y) = extract (Sum.map a id) (O.record z) := by
        funext i j
        simp only [extract,record,v]
      rwa [eq]
  choose y r b using small
  obtain ⟨z,t⟩ := ultra_exists (finUltra A) y
  have t' := (O.record_cont.tendsto z).comp t
  refine ⟨z,funext fun i => funext fun j => ?_,
    ge_of_tendsto ((cf.comp (extract_cont (Sum.map e id))).continuousAt.tendsto.comp t')
      (.of_forall b)⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t' (.inl i)) (.inl j)) tendsto_const_nhds (by
      filter_upwards [mem_finUltra i,mem_finUltra j] with s hi hj using r s i hi j hj)

lemma anchored (cf : Continuous F) (hf : Centered E F) (x : J → G) :
    ∃ y : I → G, 0 ≤ F (O.record (Sum.elim x y)) := by
  let e (i) := (x i,0)
  obtain ⟨z,r,b⟩ := O.global_extend cf hf e Prod.fst
  obtain ⟨a,h⟩ := O.recover Prod.fst (z ∘ Sum.inl) (fun g s => by
    obtain ⟨n,hn⟩ := (s.finite_toSet.image Prod.snd).exists_notMem
    exact ⟨(g,n),fun m => hn ⟨_,m,rfl⟩,rfl⟩) (fun i j _ => congrFun (congrFun r i) j)
  let y i := a⁻¹ * z (.inr i)
  refine ⟨y,?_⟩
  have t : extract (Sum.map e id) (O.record z) =
      O.record (fun i => a * Sum.elim x y i) := by
    refine O.record_dup (z ∘ Sum.map e id) _ ?_
    rintro (i|i)
    · exact h (e i)
    · change O.k (z (.inr i)) (a * (a⁻¹ * z (.inr i))) 1 = 0
      rw [mul_inv_cancel_left,O.k_self]
  rwa [t,O.record_gauge] at b


/-- A law of test points relative to a fixed reference frame. -/
def Calibrated (m : Mean (I → G)) : Prop :=
  ∀ {J : Type} [Finite J] {F : Rec D (J ⊕ I) → ℝ}, Continuous F →
    Centered E F → ∀ x : J → G, m.expect (fun y => F (O.record (Sum.elim x y))) = 0

omit [Finite J] in
lemma Centered.smul (hf : Centered E F) (a : ℝ) : Centered E (fun r => a * F r) := by
  intro A _ e W c h
  simp only [mul_left_comm _ a, Mean.expect_const_mul,hf e W c h,mul_zero]

omit [Finite J] [Finite K] in
lemma Centered.pair {B : Rec D (K ⊕ I) → ℝ} (hf : Centered E F) (hb : Centered E B) :
    Centered E (fun r : Rec D ((J ⊕ K) ⊕ I) =>
      F (extract (Sum.map Sum.inl id) r) + B (extract (Sum.map Sum.inr id) r)) := by
  have comp {S T A : Type} (e : S → T) (g : T → A) (r : Rec D (A ⊕ I)) :
      extract (Sum.map e id) (extract (Sum.map g id) r) =
      extract (Sum.map (g ∘ e) id) r := by
    funext i j
    cases i <;> cases j <;> rfl
  intro A _ e W c h
  simp only [mul_add,Mean.expect_add,comp]
  rw [hf _ W c h, hb _ W c h,add_zero]

variable (I)

lemma exists_calibrated : ∃ m : Mean (I → G), O.Calibrated m := by
  let P (f : (I → G) → ℝ) :=
    ∃ (J : Type) (_ : Finite J) (F : Rec D (J ⊕ I) → ℝ) (x : J → G),
      Continuous F ∧ Centered E F ∧ f = fun y => F (O.record (Sum.elim x y))
  have z : P 0 :=
    ⟨Empty,inferInstance,fun _ => 0,Empty.elim,continuous_const,
      by intro A _ e W _ _; simp, rfl⟩
  have a : ∀ f g, P f → P g → P (f+g) := by
    rintro _ _ ⟨J,_,F,x,c,h,rfl⟩ ⟨K,_,B,y,d,k,rfl⟩
    refine ⟨J ⊕ K,inferInstance,_,Sum.elim x y,
      (c.comp (extract_cont _)).add (d.comp (extract_cont _)),h.pair k,?_⟩
    funext u
    exact congrArg₂ (· + ·) (congrArg F (by funext i j; cases i <;> cases j <;> rfl))
      (congrArg B (by funext i j; cases i <;> cases j <;> rfl))
  have s : ∀ (a : ℝ) f, 0 ≤ a → P f → P (a • f) := by
    rintro b _ _ ⟨J,_,F,x,c,h,rfl⟩
    exact ⟨J,inferInstance,_,x,continuous_const.mul c,h.smul b,rfl⟩
  obtain ⟨m,p⟩ := Mean.feasible P z a s (by
    rintro _ ⟨J,_,F,x,c,h,rfl⟩; exact O.anchored c h x)
  refine ⟨m,?_⟩
  intro J _ F c h x
  have t : Continuous (fun y => F (O.record (Sum.elim x y))) :=
    c.comp (O.record_cont.comp (continuous_pi (fun
      | .inl _ => continuous_const
      | .inr i => continuous_apply i)))
  have h₁ := p _ t ⟨J,inferInstance,F,x,c,h,rfl⟩
  have h₂ := p (fun y => -1 * F (O.record (Sum.elim x y))) (continuous_const.mul t)
    ⟨J,inferInstance,_,x,continuous_const.mul c,h.smul (-1),rfl⟩
  rw [Mean.expect_const_mul] at h₂
  exact le_antisymm (by simpa using h₂) h₁

end RealExperiment.OrbitKernel

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
