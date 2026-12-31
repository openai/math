module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanProd
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Edges
import Mathlib.Tactic.LinearCombination

/-!
# Equality in law from positive-coefficient calls

We use a Stone-Weierstrass version of Laplace uniqueness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Real

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma bisect (f : ℝ → ℝ)
    (h : ∀ a b, a ≤ b → |f b - f a| ≤ (exp b - exp a) * (b-a)) :
    ∀ a b, f a = f b := by
  have H (n : ℕ) (a b) (hab : a ≤ b) : 2^n * |f b - f a| ≤ (exp b - exp a) * (b-a) := by
    induction n generalizing a b with
    | zero => simpa using h a b hab
    | succ n ih =>
      rw [pow_succ]
      have e := mul_le_mul_of_nonneg_left (abs_sub_le (f b) (f ((a+b)/2)) (f a))
        (show 0 ≤ 2^n * 2 from by positivity)
      linear_combination e + 2 * ih a ((a+b)/2) (by linarith)
        + 2 * ih ((a+b)/2) b (by linarith)
  have h' (a b) (hab : a ≤ b) : f a = f b := by
    by_contra hn
    obtain ⟨n, hlt⟩ := pow_unbounded_of_one_lt
      ((exp b - exp a) * (b-a) / |f b - f a|) (by norm_num : (1:ℝ) < 2)
    exact ((div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn)))).mp hlt).not_ge (H n a b hab)
  exact fun a b => (le_total a b).elim (h' a b) (fun h => (h' b a h).symm)

private lemma exp_inc (a b x : ℝ) (hab : a ≤ b) :
    exp (max b x) - exp (max a x) -
      exp a * (max (b-x) 0 - max (a-x) 0) ∈ Icc 0 ((exp b-exp a)*(b-a)) := by
  rw [← sub_self x, max_sub_sub_right, max_sub_sub_right,
    sub_sub_sub_cancel_right, sub_self]
  have h : exp a ≤ exp b := exp_le_exp.mpr hab
  obtain hx|hx := le_total b x
  · rw [max_eq_right hx, max_eq_right (hab.trans hx), sub_self,
      sub_self, mul_zero, sub_self]
    exact ⟨le_rfl, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hab)⟩
  rw [max_eq_left hx]
  have tangent (p q : ℝ) : exp p * (q-p) ≤ exp q - exp p := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q-p)) (exp_pos p).le
    rw [← exp_add, add_sub_cancel] at e
    linarith
  have lb := le_max_left a x
  constructor
  · apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr lb)
      (sub_nonneg.mpr (max_le hab hx))).trans (tangent _ _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left lb b)
      (sub_nonneg.mpr h))
    linear_combination tangent b (max a x)

private lemma expected_inc (m : Mean X) {f : X → ℝ} (cf : Continuous f)
    (a b : ℝ) (hab : a ≤ b) :
    m.expect (fun x => exp (max b (f x))) - m.expect (fun x => exp (max a (f x))) -
      exp a * (m.expect (fun x => max (b-f x) 0) - m.expect (fun x => max (a-f x) 0))
        ∈ Icc 0 ((exp b-exp a)*(b-a)) := by
  rw [← m.expect_sub, ← m.expect_sub, ← m.expect_const_mul, ← m.expect_sub]
  exact ⟨m.ge (by fun_prop) (fun x => (exp_inc a b (f x) hab).1),
    m.le (by fun_prop) (fun x => (exp_inc a b (f x) hab).2)⟩

variable [CompactSpace X] [CompactSpace Y]

lemma Mean.exp_of_calls (m : Mean X) (n : Mean Y) {f : X → ℝ} {g : Y → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ c, m.expect (fun x => max (c-f x) 0) = n.expect (fun y => max (c-g y) 0)) :
    m.expect (fun x => exp (f x)) = n.expect (fun y => exp (g y)) := by
  have bdd := (isCompact_range cf).union (isCompact_range cg)
  obtain ⟨l,hl⟩ := bdd.bddBelow
  obtain ⟨u,hu⟩ := bdd.bddAbove
  have e := bisect (fun c => m.expect (fun x => exp (max c (f x))) -
    n.expect (fun y => exp (max c (g y))))
    (fun a b hab => by
      have e := expected_inc m cf a b hab
      rw [h, h] at e
      obtain ⟨l₁,h₁⟩ := e
      obtain ⟨l₂,h₂⟩ := expected_inc n cg a b hab
      exact _root_.abs_le.mpr ⟨by linarith only [l₁,h₂], by linarith only [l₂,h₁]⟩) l u
  have fl (x) : max l (f x) = f x := max_eq_right (hl (Or.inl ⟨x,rfl⟩))
  have gl (x) : max l (g x) = g x := max_eq_right (hl (Or.inr ⟨x,rfl⟩))
  have fu (x) : max u (f x) = u := max_eq_left (hu (Or.inl ⟨x,rfl⟩))
  have gu (x) : max u (g x) = u := max_eq_left (hu (Or.inr ⟨x,rfl⟩))
  simpa only [fl, gl, fu, gu, Mean.expect_const, sub_self, sub_eq_zero] using e

namespace SameCalls

variable {K : Type} {m : Mean X} {n : Mean Y} {f : K → X → ℝ} {g : K → Y → ℝ}

omit [CompactSpace X] [CompactSpace Y] in
lemma symm (h : SameCalls m n f g) : SameCalls n m g f :=
  fun _ _ p c => (h p c).symm

private lemma ext (m n : Mean X) (cf : ∀ i, Continuous (f i))
    (sep : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (h : SameCalls m n f f) : m = n := by
  apply Mean.ext_of_mul _ _ (fun a => ∃ (ι : Type) (_ : Fintype ι) (p : ι → K),
    a = fun x => exp (∑ i, f (p i) x))
  · exact ⟨Empty, inferInstance, Empty.elim, by simp⟩
  · rintro _ _ ⟨ι,_,p,rfl⟩ ⟨κ,_,q,rfl⟩
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim p q, funext fun _ => by
      simp [Fintype.sum_sum_type, exp_add]⟩
  · intro x y w
    exact sep x y fun i => exp_injective (w _ (continuous_exp.comp (cf i))
      ⟨Unit, inferInstance, fun _ => i, by simp [Function.comp_def]⟩)
  · rintro _ _ ⟨ι,_,p,rfl⟩
    have c : Continuous (fun x => ∑ i, f (p i) x) :=
      continuous_finsetSum _ fun _ _ => cf _
    exact m.exp_of_calls n c c (h p)

private lemma common (h : SameCalls m n f g)
    (cf : ∀ i, Continuous (f i)) (cg : ∀ i, Continuous (g i)) :
    ∃ (s : Set (K → ℝ)), IsCompact s ∧ ∃ (a : X → s) (b : Y → s)
      (ca : Continuous a) (cb : Continuous b),
      m.map a ca = n.map b cb ∧ (∀ x i, (a x).val i = f i x) ∧
        (∀ y i, (b y).val i = g i y) ∧ ∀ z, z ∈ range a ∨ z ∈ range b := by
  let s := range (fun x i => f i x) ∪ range (fun y i => g i y)
  have c := (isCompact_range (continuous_pi cf)).union (isCompact_range (continuous_pi cg))
  have : CompactSpace s := isCompact_iff_compactSpace.mp c
  refine ⟨s, c, fun x => ⟨_, Or.inl ⟨x,rfl⟩⟩, fun y => ⟨_, Or.inr ⟨y,rfl⟩⟩,
    (continuous_pi cf).subtype_mk _, (continuous_pi cg).subtype_mk _, ?_,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · apply ext _ _ (fun i => (continuous_apply i).comp continuous_subtype_val)
      (fun _ _ e => Subtype.ext (funext e))
    intro ι _ p r
    rw [Mean.expect_map, Mean.expect_map]
    · exact h p r
    all_goals
      exact (continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (continuous_apply (p i)).comp continuous_subtype_val)).max continuous_const
  · rintro ⟨_,⟨x,rfl⟩|⟨y,rfl⟩⟩
    · exact Or.inl ⟨x,rfl⟩
    · exact Or.inr ⟨y,rfl⟩

lemma realize (h : SameCalls m n f g)
    (cf : ∀ i, Continuous (f i)) (cg : ∀ i, Continuous (g i)) (hm : m.Full) (x : X) :
    ∃ y, ∀ i, f i x = g i y := by
  obtain ⟨s,c,a,b,ca,cb,e,af,bg,-⟩ := h.common cf cg
  have := isCompact_iff_compactSpace.mp c
  have r := congrArg Mean.support e
  rw [m.support_map, n.support_map, m.full_iff.mp hm] at r
  obtain ⟨y,_,h⟩ := r.subset (mem_image_of_mem a (mem_univ x))
  exact ⟨y, fun i => by rw [← af, ← bg, h]⟩

lemma comp (h : SameCalls m n f g)
    (cf : ∀ i, Continuous (f i)) (cg : ∀ i, Continuous (g i))
    {u : (K → ℝ) → ℝ} (cu : Continuous u) :
    m.expect (fun x => u (fun i => f i x)) = n.expect (fun y => u (fun i => g i y)) := by
  obtain ⟨s,_,a,b,ca,cb,e,af,bg,-⟩ := h.common cf cg
  have c : Continuous (fun z : s => u z.val) := cu.comp continuous_subtype_val
  calc
    _ = m.expect (fun x => u (a x).val) :=
      m.congr (fun x => congrArg u (funext (af x)).symm)
    _ = n.expect (fun y => u (b y).val) := by
      rw [← m.expect_map a ca c, ← n.expect_map b cb c, e]
    _ = _ := n.congr (fun y => congrArg u (funext (bg y)))

lemma upgrade (h : SameCalls m n f g)
    (cf : ∀ i, Continuous (f i)) (cg : ∀ i, Continuous (g i))
    (hm : m.Full) (hn : n.Full) {u : X → ℝ} {v : Y → ℝ}
    (cu : Continuous u)
    (hu : ∀ x y, (∀ i, f i x = g i y) → u x = v y) :
    m.expect u = n.expect v := by
  obtain ⟨s,c,a,b,ca,cb,e,af,bg,cov⟩ := h.common cf cg
  have := isCompact_iff_compactSpace.mp c
  have r := congrArg Mean.support e
  rw [m.support_map, n.support_map, m.full_iff.mp hm, n.full_iff.mp hn,
    image_univ, image_univ] at r
  have sa : Function.Surjective a := fun z => (cov z).elim id (fun h => r.symm.subset h)
  have sb : Function.Surjective b := fun z => (cov z).elim (fun h => r.subset h) id
  choose j hj using sb
  let w z := v (j z)
  have wa (x) : w (a x) = u x :=
    (hu x _ (fun i => by rw [← af, ← bg, hj])).symm
  have wb (y) : w (b y) = v y := by
    obtain ⟨x,hx⟩ := sa (b y)
    rw [← hx, wa]
    exact hu _ _ (fun i => by rw [← af, ← bg, hx])
  have cw : Continuous w :=
    (ca.isClosedMap.isQuotientMap ca sa).continuous_iff.mpr (cu.congr fun x => (wa x).symm)
  rw [← m.congr wa, ← n.congr wb, ← m.expect_map a ca cw, ← n.expect_map b cb cw, e]

end SameCalls

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
