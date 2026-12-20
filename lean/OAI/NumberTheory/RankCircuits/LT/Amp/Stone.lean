module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Defs
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B D : Amp X} {s t : Set X} {f g : X → ℂ} {C C' : ℝ}

/-- Multiplicative family of tests. -/
structure Tests (P : (X → ℂ) → Prop) : Prop where
  cont : ∀ ⦃f⦄, P f → Continuous f
  one : P (fun _ => 1)
  mul : ∀ ⦃f g⦄, P f → P g → P (fun x => f x * g x)
  conj : ∀ ⦃f⦄, P f → P (fun x => star (f x))

inductive Span (P : (X → ℂ) → Prop) : (X → ℂ) → Prop
| of {f : X → ℂ} : P f → Span P f
| left (c : ℂ) {f : X → ℂ} : Span P f → Span P (fun x => c * f x)
| add {f g : X → ℂ} : Span P f → Span P g → Span P (fun x => f x + g x)

variable {P : (X → ℂ) → Prop}

lemma Span.cont (hf : Span P f) (T : Tests P) : Continuous f := by
  induction hf with
  | of h => exact T.cont h
  | left _ _ ih => exact continuous_const.mul ih
  | add _ _ ih ih' => exact ih.add ih'

lemma Span.conj (hf : Span P f) (T : Tests P) : Span P (fun x => star (f x)) := by
  induction hf with
  | of h => exact .of (T.conj h)
  | left c _ ih => simpa only [star_mul'] using left (star c) ih
  | add _ _ ih ih' => simpa only [star_add] using add ih ih'

lemma Span.mul (hf : Span P f) (hg : Span P g) (T : Tests P) :
    Span P (fun x => f x * g x) := by
  induction hf with
  | of h =>
    induction hg with
    | of h' => exact .of (T.mul h h')
    | left c _ ih => simpa only [mul_left_comm _ c] using left c ih
    | add _ _ ih ih' => simpa only [mul_add] using add ih ih'
  | left c _ ih => simpa only [mul_assoc] using left c ih
  | add _ _ ih ih' => simpa only [add_mul] using add ih ih'

def Tests.alg (T : Tests P) (p : s → Y) : StarSubalgebra ℂ C(Y,ℂ) where
  carrier := {u | ∃ f, Span P f ∧ ∀ x : s, u (p x) = f x}
  mul_mem' := by
    rintro _ _ ⟨_,h,e⟩ ⟨_,h',e'⟩
    exact ⟨_,h.mul h' T, fun x => by rw [ContinuousMap.mul_apply,e,e']⟩
  add_mem' := by
    rintro _ _ ⟨_,h,e⟩ ⟨_,h',e'⟩
    exact ⟨_,h.add h', fun x => by rw [ContinuousMap.add_apply,e,e']⟩
  algebraMap_mem' c := ⟨_,Span.left c (.of T.one), fun _ => (mul_one c).symm⟩
  star_mem' := by
    rintro _ ⟨_,h,e⟩
    exact ⟨_,h.conj T, fun x => congrArg star (e x)⟩

/-- Approximation of functions separated by tests on a compact. -/
lemma Tests.approx (T : Tests P) (hs : IsCompact s)
    (hf : ContinuousOn f s)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ g, P g → g x = g y) → f x = f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Span P g ∧ ∀ x ∈ s, dist (f x) (g x) ≤ ε := by
  have := isCompact_iff_compactSpace.mp hs
  let q : s → {g // P g} → ℂ := fun x g => g.1 x
  have cq : Continuous q :=
    continuous_pi (fun g => (T.cont g.2).comp continuous_subtype_val)
  have := isCompact_iff_compactSpace.mp (isCompact_range cq)
  let p : C(s, Set.range q) := ⟨Set.rangeFactorization q,cq.subtype_mk _⟩
  have hp : IsQuotientMap p := p.continuous.isClosedMap.isQuotientMap
    p.continuous Set.rangeFactorization_surjective
  let v : C(s,ℂ) := ⟨_,hf.domRestrict⟩
  have e : Function.FactorsThrough v p := fun x y eq =>
    hsep x x.2 y y.2 (fun _ h => congrFun (congrArg Subtype.val eq) ⟨_,h⟩)
  let w := hp.lift v e
  have ew (x : s) : w (p x) = f x :=
    ContinuousMap.congr_fun (hp.lift_comp v e) x
  have sep : (T.alg p).SeparatesPoints := by
    intro x y h
    obtain ⟨g,hg⟩ := Function.ne_iff.mp (Subtype.coe_injective.ne h)
    let a : C(Set.range q, ℂ) := ⟨_,(continuous_apply g).comp continuous_subtype_val⟩
    exact ⟨a, ⟨a, ⟨_,.of g.2,fun _ => rfl⟩,rfl⟩,hg⟩
  have hw : w ∈ (T.alg p).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep]
    trivial
  change w ∈ closure ((T.alg p : Set C(Set.range q, ℂ))) at hw
  obtain ⟨a,⟨g,hg,e'⟩,b⟩ := Metric.mem_closure_iff.mp hw ε hε
  refine ⟨g,hg,fun x hx => ?_⟩
  simpa only [ew,e'] using
    (ContinuousMap.dist_le hε.le).mp b.le (p ⟨x,hx⟩)

lemma Span.vanish (hf : Span P f) (T : Tests P) (h : ∀ g, P g → A g = 0) :
    A f = 0 := by
  induction hf with
  | of hf => exact h _ hf
  | left c hf ih => rw [eval_left _ _ (hf.cont T), ih, mul_zero]
  | add hf hg ih ih' => rw [eval_add _ (hf.cont T) (hg.cont T), ih, ih', add_zero]

lemma Tests.vanish (T : Tests P) (h : ∀ g, P g → A g = 0)
    (hs : IsCompact s) (H : A.Bound C s)
    (hf : Continuous f)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, (∀ g, P g → g x = g y) → f x = f y) :
    A f = 0 := by
  have b (ε : ℝ) (hε : 0 < ε) : dist (A f) 0 ≤ C * ε := by
    obtain ⟨g,hg,e⟩ := T.approx hs hf.continuousOn hsep hε
    simpa only [hg.vanish T h] using H.dist hf (hg.cont T) hε.le e
  have t : Tendsto (fun ε => C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (C*0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)
  simpa using ge_of_tendsto t (eventually_nhdsWithin_of_forall b)

lemma Tests.eval_eq (T : Tests P) (h : ∀ g, P g → A g = B g)
    (hf : Continuous f)
    (hsep : ∀ x y, (∀ g, P g → g x = g y) → f x = f y) :
    A f = B f := by
  obtain ⟨_,_,hs,H⟩ := (A-B).bounded
  rw [← sub_eq_zero, ← sub_apply]
  exact T.vanish (fun g p => sub_eq_zero.mpr (h g p)) hs H hf
    (fun x _ y _ => hsep x y)

lemma Tests.ext_amp (T : Tests P) (hsep : ∀ x y, (∀ g, P g → g x = g y) → x = y)
    (h : ∀ g, P g → A g = B g) : A = B :=
  ext fun f hf => T.eval_eq h hf fun x y e => congrArg f (hsep x y e)

end OAI.NumberTheory.RankCircuits.LT.Amp
