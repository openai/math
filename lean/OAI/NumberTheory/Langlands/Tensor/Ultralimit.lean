module

public import OAI.NumberTheory.Langlands.Tensor.TopologyContinuity

/-!
# Ultralimits with varying coefficients

For passage up the field tower, and to the residue field. Arrays in the
target field have representatives over a family of fields, via a
*relation* (not necessarily a map) that respects arithmetic and gives
convergence of charges. Under a gap limit hypothesis, given prices
on these fields we build a price over the target by taking the limit
on representatives; the price laws also transfer this way.
-/

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K ι : Type} [Field K] {E : ι → Type} [∀ i, Field (E i)]

@[expose] public section

namespace Tariff

/-- Representation of the valued coefficients over varying fields.

-/
structure ApproxScalars (τ : Tariff K) (v : ∀ i, Tariff (E i)) (l : Filter ι)
    (R : K → (∀ i, E i) → Prop) : Prop where
  total : ∀ a, ∃ b, R a b
  zero : R 0 (fun _ => 0)
  one : R 1 (fun _ => 1)
  sub : ∀ {a b x y}, R a x → R b y → R (a-b) (fun i => x i - y i)
  mul : ∀ {a b x y}, R a x → R b y → R (a*b) (fun i => x i * y i)
  charge : ∀ {a x}, R a x → Tendsto (fun i => (v i).charge (x i)) l (𝓝 (τ.charge a))
  side : Tendsto (fun i => (v i).side) l (𝓝 τ.side)

/-- Representation including convergence of matrix charges. -/
structure Approx (τ : Tariff K) (v : ∀ i, Tariff (E i)) (l : Filter ι)
    (R : K → (∀ i, E i) → Prop) : Prop extends ApproxScalars τ v l R where
  op : ∀ {α β : Type} [Finite α] [Finite β] {M : Matrix β α K}
    {N : ∀ i, Matrix β α (E i)}, (∀ a b, R (M a b) (fun i => N i a b)) →
      Tendsto (fun i => (v i).op (N i)) l (𝓝 (τ.op M))

end Tariff

/-- Limit on represented arrays. -/
def Price.LimitOf (q : Price X K) (p : ∀ i, Price X (E i)) (l : Filter ι)
    (R : K → (∀ i, E i) → Prop) : Prop :=
  ∀ ⦃α⦄ [Finite α] (A : Format X α)
    ⦃t : α → K⦄ ⦃u : ∀ i, α → E i⦄, (∀ a, R (t a) (fun i => u i a)) →
    Tendsto (fun i => (p i).eval A (u i)) l (𝓝 (q.eval A t))

end

variable {α β : Type} {τ : Tariff K} {v : ∀ i, Tariff (E i)} {l : Filter ι}
  {R : K → (∀ i, E i) → Prop} {q : Price X K} {p : ∀ i, Price X (E i)}

public section

namespace Tariff.ApproxScalars

variable (h : τ.ApproxScalars v l R)
include h


theorem selector : ∃ f : ∀ i, K → E i, (∀ i, f i 0 = 0) ∧ ∀ a, R a (fun i => f i a) := by
  classical
  choose g hg using h.total
  refine ⟨fun i a => if a = 0 then 0 else g a i, by simp, fun a => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using h.zero
  · simpa [ha] using hg a

theorem add {a b x y} (hx : R a x) (hy : R b y) :
    R (a+b) (fun i => x i + y i) := by
  simpa using h.sub hx (h.sub h.zero hy)

theorem sum [Finite α] {t : α → K} {u : ∀ i, α → E i}
    (hr : ∀ a, R (t a) (fun i => u i a)) :
    R (∑ᶠ a, t a) (fun i => ∑ᶠ a, u i a) := by
  classical
  let := Fintype.ofFinite α
  simp only [finsum_eq_sum_of_fintype]
  generalize (Finset.univ : Finset α) = s
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact h.add (hr a) ih

theorem vec [Finite α] {t : α → K} {u : ∀ i, α → E i}
    (hr : ∀ a, R (t a) (fun i => u i a)) :
    Tendsto (fun i => (v i).vec (u i)) l (𝓝 (τ.vec t)) := by
  simp only [vec_eq]
  exact tendsto_soft h.side (fun a => h.charge (hr a))


theorem nonarch (hτ : τ.side = 0) (hv : ∀ i, (v i).side = 0) :
    τ.Approx v l R := by
  refine ⟨h, ?_⟩
  intro α β _ _ M N hr
  simp only [op_nonarch _ hτ, op_nonarch _ (hv _)]
  exact h.vec fun _ => hr ..

end Tariff.ApproxScalars

namespace Price.LimitOf
variable (h : q.LimitOf p l R)
include h

theorem bot_iff [NeBot l] (hr : τ.ApproxScalars v l R)
    (hp : ∀ i, (p i).WeakLaw (v i)) [Finite α] {A : Format X α} {t : α → K} :
    q.eval A t = ⊥ ↔ t = 0 := by
  constructor
  · intro hz
    obtain ⟨f, _, hf⟩ := hr.selector
    funext a
    refine τ.charge_eq_bot.mp (le_bot_iff.mp ?_)
    rw [← hz]
    exact le_of_tendsto_of_tendsto' (hr.charge (hf _))
      (h A (u := fun i => f i ∘ t) (fun a => hf (t a)))
      (fun i => (hp i).entry_le A (f i ∘ t) a)
  · rintro rfl
    exact tendsto_nhds_unique_of_eventuallyEq
      (h A (t := 0) (u := fun _ => 0) (fun _ => hr.zero)) tendsto_const_nhds
      (Eventually.of_forall (fun i => (hp i).bot_iff.mpr rfl))


theorem width [NeBot l] (hr : τ.ApproxScalars v l R)
    (hp : ∀ i, (p i).WeakLaw (v i)) (s : Finset X) :
    Tendsto (fun i => (p i).width (v i) s) l (𝓝 (q.width τ s)) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  simp only [Price.width, dite_eq_left hs]
  have ne : q.eval (.diag s hs) (fun _ : Bool => 1) ≠ ⊥ :=
    (h.bot_iff hr hp).not.mpr (Function.ne_iff.mpr ⟨false,one_ne_zero⟩)
  exact ((((continuousAt_unbotD 0 ne).tendsto.comp
    (h _ (u := fun _ _ => 1) (fun _ => hr.one))).div_const _).sub hr.side)

theorem cost [NeBot l] (hr : τ.ApproxScalars v l R)
    [Finite α] [Finite β] {A : Format X α} {B : Format X β}
    {M : Matrix β α K} {N : ∀ i, Matrix β α (E i)}
    (hM : ∀ a b, R (M a b) (fun i => N i a b))
    {c : ι → WithBot ℝ} {z} (hc : Tendsto c l (𝓝 z))
    (hp : ∀ i, (p i).CostLE A B (N i) (c i)) :
    q.CostLE A B M z := by
  intro γ _ C t
  obtain ⟨f, _, hf⟩ := hr.selector
  let u := fun i => f i ∘ t
  exact le_of_tendsto_of_tendsto'
    (h _ (u := fun i => act (N i) (u i)) (fun a => hr.sum (fun b =>
      hr.mul (hM a.1 b) (hf (t (b, a.2))))))
    ((h _ (u := u) (fun a => hf (t a))).add hc)
    (fun i => hp i C (u i))

/-- Transfer of the price laws to the limit. -/
theorem law [NeBot l] (hr' : τ.Approx v l R)
    (hp : ∀ i, (p i).Law (v i)) :
    q.Law τ := by
  have hr := hr'.toApproxScalars
  have weak i := (hp i).toWeakLaw
  have w := h.width hr weak
  obtain ⟨f, _, hf⟩ := hr.selector
  have tlim {α} [Finite α] (A : Format X α) (t) :=
    h A (t := t) (u := fun i => f i ∘ t) (fun a => hf (t a))
  refine ⟨⟨⟨?_⟩, h.bot_iff hr weak, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro α β _ _ x M
    let N := fun i => M.map (f i)
    have hm (a b) : R (M a b) (fun i => N i a b) := hf (M a b)
    exact h.cost hr hm (hr'.op hm) (fun i => (hp i).matrix ..)
  · intro α β _ _ A B t u
    exact tendsto_nhds_unique_of_eventuallyEq
      (h (A.prod B) (u := fun i a => f i (t a.1) * f i (u a.2)) (fun _ => hr.mul (hf _) (hf _)))
      ((tlim A t).add (tlim B u))
      (Eventually.of_forall (fun i => (hp i).prod A B (f i ∘ t) (f i ∘ u)))
  · exact fun x => tendsto_nhds_unique_of_eventuallyEq (tlim _ _) (hr.charge (hf x))
      (Eventually.of_forall (fun i => (hp i).scalar _))
  · intro α _ x t
    exact tendsto_nhds_unique_of_eventuallyEq (tlim _ _)
      (hr.vec (u := fun i => f i ∘ t) (fun a => hf (t a)))
      (Eventually.of_forall (fun i => (hp i).single ..))
  · intro J α _ _ s hs A hA t
    exact tendsto_nhds_unique_of_eventuallyEq (tlim _ _)
      (tendsto_soft ((w s).add hr.side)
        (g := fun i j => (p i).eval (A j) (f i ∘ t j)) (fun j => tlim _ (t j)))
      (Eventually.of_forall (fun i => (hp i).direct s hs A hA (fun j => f i ∘ t j)))
  · intro J α _ _ s hs A hA t
    exact le_of_tendsto_of_tendsto'
      (h _ (u := fun i a => ∑ᶠ j, f i (t j a)) (fun a => hr.sum (fun j => hf (t j a))))
      (tendsto_soft ((w s).add (tendsto_const_nhds.mul hr.side))
        (g := fun i j => (p i).eval A (f i ∘ t j)) (fun j => tlim A (t j)))
      (fun i => (hp i).sum_le s hs hA (fun j => f i ∘ t j))
  · exact fun s => ge_of_tendsto' (w s) (fun i => (hp i).width_nonneg s)
  · intro α β _ _ x y B t
    exact le_of_tendsto_of_tendsto' (tlim _ t)
      ((tlim _ t).add ((WithBot.continuous_coe.tendsto _).comp ((w _).mul_const _)))
      (fun i => (hp i).move x y B _)

end Price.LimitOf
end

namespace Price

private theorem upper_ultra {u : Ultrafilter ι} {f g : ι → WithBot ℝ} {b}
    (hg : Tendsto g u (𝓝 b)) (h : ∀ i, f i ≤ g i) :
    ∃ a, Tendsto f u (𝓝 a) := by
  obtain ⟨c,hc⟩ := exists_gt b
  obtain ⟨a,_,ha⟩ := isCompact_iff_ultrafilter_le_nhds.mp
    (isCompact_Icc (a := ⊥) (b := c)) (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), f i ∈ Set.Icc ⊥ c from
      (hg.eventually_le_const hc).mono (fun i hi => ⟨bot_le,(h i).trans hi⟩)))
  exact ⟨a,ha⟩

variable {u : Ultrafilter ι} {d : X → X → ℝ}

private theorem upper_eval {s : Finset X} (hs : s.Nonempty)
    {A : Format X α} [Finite α] (hA : A.On s)
    (hr : τ.ApproxScalars v u R) (hp : ∀ i, (p i).Law (v i))
    {w : ι → ℝ} {z} (wlim : Tendsto w u (𝓝 z))
    (hw : ∀ i, (p i).width (v i) s + (s.card + 1) * (v i).side ≤ w i)
    {t : α → K} {x : ∀ i, α → E i} (hx : ∀ a, R (t a) (fun i => x i a)) :
    ∃ g : ι → WithBot ℝ, Tendsto g u (𝓝 (soft z (fun a => τ.charge (t a)))) ∧
      ∀ i, (p i).eval A (x i) ≤ g i :=
  ⟨fun i => soft (w i) (fun a => (v i).charge (x i a)),
    tendsto_soft wlim (fun a => hr.charge (hx a)),
    fun i => ((hp i).entries_upper hs hA _).trans (soft_parameter (hw i) _)⟩

private theorem eval_limit (hr : τ.ApproxScalars v u R) (hp : ∀ i, (p i).Law (v i))
    (hd : ∀ x y, Tendsto (fun i => (p i).gap (v i) x y) u (𝓝 (d x y)))
    [Finite α] (A : Format X α) (t : α → K) :
    ∃ b, ∀ x : ∀ i, α → E i, (∀ a, R (t a) (fun i => x i a)) →
      Tendsto (fun i => (p i).eval A (x i)) u (𝓝 b) := by
  rcases A.support.eq_empty_or_nonempty with e | hs
  · cases isEmpty_or_nonempty α
    · exact ⟨⊥,fun _ _ => tendsto_const_nhds.congr
        (fun i => ((hp i).bot_iff.mpr (Subsingleton.elim ..)).symm)⟩
    let a := Classical.arbitrary α
    have ha (b : α) : b = a := A.sep (fun _ => A.on_support (by simp [e]) ..)
    exact ⟨τ.charge (t a), fun x hx => (hr.charge (hx a)).congr
      (fun i => ((hp i).spike A (x i) a (fun b hn => (hn (ha b)).elim)).symm)⟩
  -- Uniform upper soft parameter.
  let s := A.support
  let o := hs.choose
  let w := fun i => (∑ y ∈ s, (p i).gap (v i) o y) + (s.card + 1) * (v i).side
  let z := (∑ y ∈ s, d o y) + (s.card + 1) * τ.side
  have wlim : Tendsto w u (𝓝 z) :=
    (tendsto_finsetSum s (fun y _ => hd o y)).add (tendsto_const_nhds.mul hr.side)
  have hw (i) : (p i).width (v i) s + (s.card + 1) * (v i).side ≤ w i :=
    add_le_add_left ((hp i).width_star s o) _
  -- A fixed representative has a limit.
  obtain ⟨f, _, hf⟩ := hr.selector
  let y := fun i => f i ∘ t
  obtain ⟨_, hg, le⟩ := upper_eval hs A.on_support hr hp wlim hw
    (x := y) (fun a => hf (t a))
  obtain ⟨b,hb⟩ := upper_ultra hg le
  refine ⟨b, fun x hx => ?_⟩
  -- Another differs infinitesimally; compare by the soft sum bound.
  obtain ⟨_, hg', le'⟩ := upper_eval hs A.on_support hr hp wlim hw
    (x := x - y) (t := fun a => t a - t a)
    (fun a => hr.sub (hx a) (hf (t a)))
  rw [soft_eq_bot.mpr (fun a => τ.charge_eq_bot.mpr (sub_self (t a)))] at hg'
  refine tendsto_seminorm (P := fun i (z : ∀ i, α → E i) => (p i).eval A (z i))
    (f := fun _ => y) (g := fun _ => x) hb
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg'
      (fun _ => bot_le) le')
    wlim (Eventually.of_forall fun i _ => (hp i).eval_neg A _) ?_
  refine Eventually.of_forall fun i j => ?_
  have h := ((hp i).sum_le s hs A.on_support (fun b => j b i)).trans (soft_parameter (hw i) _)
  simp only [finsum_eq_sum_of_fintype, ← Finset.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

/-- Existence of an ultralimit price. -/
public theorem exists_limitOf (hr : τ.Approx v u R)
    (hp : ∀ i, (p i).Law (v i))
    (hd : ∀ x y, Tendsto (fun i => (p i).gap (v i) x y) u (𝓝 (d x y))) :
    ∃ q : Price X K, q.LimitOf p u R ∧ q.Law τ ∧ ∀ x y, q.gap τ x y = d x y := by
  have hr₀ := hr.toApproxScalars
  let b {α} [Finite α] (A : Format X α) (t) := (eval_limit hr₀ hp hd A t).choose
  have hb {α} [Finite α] (A : Format X α) (t) := (eval_limit hr₀ hp hd A t).choose_spec
  let q : Price X K := Test.lift @b (by
    intro α β _ _ A t B t' j hj
    obtain ⟨f, hzero, hf⟩ := hr.selector
    refine tendsto_nhds_unique_of_eventuallyEq
      (hb A t (fun i => f i ∘ t) (fun a => hf _))
      (hb B t' (fun i => f i ∘ t') (fun a => hf _))
      (Eventually.of_forall fun i => ?_)
    exact (p i).eval_pad j hj.fmt
      (fun a => congrArg (f i) (hj.coeff a))
      (fun a ha => (congrArg (f i) (hj.zero a ha)).trans (hzero i)))
  have hq : q.LimitOf p u R := by
    intro α _ A t x hx
    rw [eval]
    simp only [q, Test.lift_mk]
    exact hb A t x hx
  exact ⟨q,hq,hq.law hr hp, fun x y => tendsto_nhds_unique
    (hq.width hr₀ (fun i => (hp i).toWeakLaw) _) (hd x y)⟩

end Price
end OAI.NumberTheory.Langlands.Tensor
