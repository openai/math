module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.Rescaling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.ProductFormula

/-!
# Product formulas

Change one coordinate at a time. As long as the squared distances
change by the right factor then so do the fee differences.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T]

variable {ι : Type} {P : ι → Port S}

theorem Filled.graft
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    [WSpace X] [WSpace Y] [WSpace Z]
    {a : ι → X} {b : ι → Y} {f : S → X} {g : S → Y}
    (hf : Filled P a f) (hg : Filled P b g)
    {q : X → Y → Z} (hw : WMap₂ q) :
    Filled P (fun i => q (a i) (b i)) (fun z => q (f z) (g z)) where
  continuous := hw.continuous.comp (hf.continuous.prodMk hg.continuous)
  eq i _ hz := by simp [hf.eq i hz,hg.eq i hz]
  weakHarmonic t := (hf.weakHarmonic t).map₂ (hg.weakHarmonic t) hw

variable [MeromorphicJets.ImmersionExistence]

theorem Shell.of_prerequisites.{u,v,w} : Shell.{u,v,w} where
  fee_map₂ {S} _ _ _ _ {ι} _ {P} hp
      {X} _ _ _ _ _ _ _ {Y} _ _ _ _ _ _ _ {Z} _ _ _ _ _ _ _ {g} hw hd a b := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y⟩ := ‹Nonempty Y›
    have lx : Leg P (fun i x => g x (b i)) 1 := by
      obtain ⟨v,hv⟩ := (hp.rates Y).solve b
      refine ⟨fun i u w => by simp [hd],
        fun hf => ⟨_,hf.graft hv hw,fun i z => ⟨dist (b i) (v z)^2,fun w => by rw [hd,one_mul]⟩⟩⟩
    have ly : Leg P (fun _ y => g x y) 1 :=
      ⟨fun i u w => by simp [hd],
        fun hf => ⟨_,(filled_const x).graft hf hw,fun _ _ => ⟨0,fun _ => by simp [hd]⟩⟩⟩
    rw [lx.fee_eq hp a x, ly.fee_eq hp b y, (hp.rates Z).const]
    ring

-- Assembling a tuple (as in Coat's WeakHarmonic.flat).
omit [MeromorphicJets.ImmersionExistence] in
theorem Filled.family
    {J : Type*} {X : J → Type*} [∀ j, MetricSpace (X j)] [∀ j, WSpace (X j)]
    {Y : Type*} [MetricSpace Y] [WSpace Y]
    {g : (∀ j, X j) → Y} (hc : Continuous g)
    (hw : ∀ (u : ∀ j, C(Circle, X j)) (v : C(Circle, Y)),
      (∀ z, g (fun j => u j z) = v z) → g (fun j => wCenter (u j)) = wCenter v)
    {a : ι → ∀ j, X j} {f : S → ∀ j, X j}
    (hf : ∀ j, Filled P (fun i => a i j) (fun z => f z j)) :
    Filled P (g ∘ a) (g ∘ f) where
  continuous := hc.comp (continuous_pi fun j => (hf j).continuous)
  eq i _ hz := congrArg g (funext fun j => (hf j).eq i hz)
  weakHarmonic t := by
    have h := fun j => (hf j).weakHarmonic t
    refine ⟨hc.comp_continuousOn (continuousOn_pi.mpr (fun j => (h j).continuousOn)), ?_⟩
    intro φ hφ hm v hv
    let b (j : J) : C(Circle, X j) := ⟨fun z => f (t (φ z)) j,
      ((h j).continuousOn.comp hφ.1 hm).comp_continuous continuous_subtype_val
        (fun z => sphere_subset_closedBall z.prop)⟩
    rw [← hw b v (fun z => (hv z).symm)]
    exact congrArg g (funext fun j => (h j).center φ hφ hm (b j) (fun _ => rfl))

theorem Mosaic.of_prerequisites.{u,v,w} : Mosaic.{u,v,w} where
  add_finite {S} _ _ _ _ {ι} _ {P} hp
      {J} _ {X} _ _ _ _ _ _ _ {Y} _ _ _ _ _ _ {g} hw {r} hd a := by
    classical
    let x : ∀ j, X j := Classical.ofNonempty
    have : Nonempty Y := ⟨g x⟩
    have hc : Continuous g := by
      refine continuous_iff_continuousAt.mpr fun b => ?_
      apply tendsto_iff_dist_tendsto_zero.mpr
      have e (c) : dist (g c) (g b) = Real.sqrt (∑ j, r j * dist (c j) (b j)^2) := by
        rw [← hd, Real.sqrt_sq dist_nonneg]
      have h : Continuous (fun c : ∀ j, X j => Real.sqrt (∑ j, r j * dist (c j) (b j)^2)) := by
        fun_prop
      simp_rw [e]
      simpa using h.tendsto b
    let freeze (s : Finset J) (i : ι) (j : J) := if j ∈ s then a i j else x j
    suffices ∀ s, fee P (g ∘ freeze s) = ∑ j ∈ s, r j * fee P (fun i => a i j) by
      simpa only [show freeze Finset.univ = a by ext; simp [freeze]] using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [Function.comp_def,freeze,(hp.rates Y).const]
    | @insert j s hj ih =>
      let put (c : ∀ k, X k) (v : X j) := Function.update c j v
      let k (i) (v) := g (put (freeze s i) v)
      have dp (c d : ∀ k, X k) (v w : X j) :
          dist (g (put c v)) (g (put d w)) ^ 2 =
            r j * dist v w ^ 2 + ∑ l ∈ Finset.univ.erase j, r l * dist (c l) (d l)^2 := by
        rw [hd, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [put, Function.update_self]
        congr 1
        exact Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
      have leg : Leg P k (r j) := by
        refine ⟨fun i v w => by simp [k,dp], ?_⟩
        intro b f hf
        let c (z : S) (l) := SurfaceEnergy.fill P (fun i => freeze s i l) z
        let q (i) := put (freeze s i) (b i)
        let v (z) := put (c z) (f z)
        have h : Filled P (g ∘ q) (g ∘ v) := by
          refine Filled.family hc hw (fun l => ?_)
          by_cases e : l = j
          · subst l
            simpa [q,v,put] using hf
          · simp only [q,v,put,Function.update_of_ne e]
            exact hp.filled _
        exact ⟨_,h,fun i z => ⟨_, fun y => dp _ (c z) y (f z)⟩⟩
      have e : g ∘ freeze (insert j s) = fun i => k i (a i j) := by
        ext i
        refine congrArg g (funext fun l => ?_)
        by_cases eq : l = j
        · subst l; simp [freeze,put]
        · simp [freeze,put,eq]
      have e0 : g ∘ freeze s = fun i => k i (x j) := by
        ext i
        refine congrArg g (funext fun l => ?_)
        by_cases eq : l = j
        · subst l; simp [freeze,put,hj]
        · simp [put,eq]
      rw [Finset.sum_insert hj, ← ih, e, e0]
      exact leg.fee_eq hp _ _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
