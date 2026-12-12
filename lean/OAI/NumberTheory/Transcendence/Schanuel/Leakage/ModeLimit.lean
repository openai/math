module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitCenters

/-!
# Leakage on a pointed ultralimit

Eventual vanishing at the moving basepoint lets the leakage function descend to the
ultralimit. Its Lipschitz, convexity and submean bounds persist.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps

open Circuit CAT Presentation Filter MeasureTheory
open scoped Topology

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} (P : RowMaps E.cold)
    (M : ThermalReg w) {A : ThermalReg w} (f : PostMat (M ◇ A))

def modeLeak (x y : E A) : ℝ :=
  P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) f

lemma modeLeak_nonneg (x y : E A) : 0 ≤ P.modeLeak M f x y :=
  dist_nonneg

section

/-- W submean for fixed matrices. -/
lemma modeLeak_wCenter (x y : C(Circle, E A)) :
    P.modeLeak M f (wCenter x) (wCenter y)
      ≤ ∫ z, P.modeLeak M f (x z) (y z) ∂circleMeasure := by
  let c := E.cold M
  let pack (u : C(Circle, E A)) : C(Circle, E (M ◇ A)) :=
    ⟨_, (isometry_pack_left c).continuous.comp u.continuous⟩
  have hp (u : C(Circle, E A)) : c ⊠ wCenter u = wCenter (pack u) := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ c)
      u (pack u) fun _ => rfl
  let g := shear (M ◇ A) f
  let v : C(Circle, E (double w ◇ M ◇ A)) := ⟨_,
    P.wMap_paste.continuous.comp ((pack x).continuous.prodMk (pack y).continuous)⟩
  let v' : C(Circle, E (double w ◇ M ◇ A)) := ⟨_, (PreservesInterpolation.wMap_run g).continuous.comp v.continuous⟩
  change dist (P.paste (c ⊠ wCenter x) (c ⊠ wCenter y)) (run g _) ≤ _
  rw [hp, hp, P.wMap_paste.map (pack x) (pack y) v (fun _ => rfl),
    (PreservesInterpolation.wMap_run g).map v v' fun _ => rfl]
  exact dist_wCenter_le v v'

private lemma two_sided {X : Type*} [MetricSpace X] {d : X → X → ℝ}
    (h : ∀ x y x' y', d x y ≤ d x' y' + 2 * max (dist x x') (dist y y')) :
    LipschitzWith 2 (Function.uncurry d) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨x, y⟩ ⟨x', y'⟩
  rw [Prod.dist_eq, Real.dist_eq, abs_sub_le_iff, NNReal.coe_ofNat]
  constructor
  · rw [sub_le_iff_le_add']
    exact h x y x' y'
  · rw [sub_le_iff_le_add', dist_comm x, dist_comm y]
    exact h x' y' x y

variable [ShearLaws]

lemma modeLeak_lip (x y x' y' : E A) :
    P.modeLeak M f x y ≤ P.modeLeak M f x' y' + 2 * max (dist x x') (dist y y') := by
  let c := E.cold M
  simpa only [modeLeak, dist_pack_left] using P.law.lip (c ⊠ x) (c ⊠ y) (c ⊠ x') (c ⊠ y') f

lemma modeLeak_lipschitz : LipschitzWith 2 (Function.uncurry (P.modeLeak M f)) :=
  two_sided (P.modeLeak_lip M f)

lemma modeLeak_chord (x y x' y' : E A) (t : unitInterval) :
    P.modeLeak M f (chord x x' t) (chord y y' t)
      ≤ (1 - (t : ℝ)) * P.modeLeak M f x y + t * P.modeLeak M f x' y' := by
  rw [modeLeak, (isometry_pack_left _).map_chord, (isometry_pack_left _).map_chord]
  exact P.law.chord ..

end

/-! ## Ultralimit -/

variable {α : Type*}

def EventuallyZeroLeakage (U : Ultrafilter α) (o : α → E A) : Prop :=
  ∀ᶠ n in (U : Filter α), P.modeLeak M f (o n) (o n) = 0

variable {U : Ultrafilter α} {o : α → E A}

/-- Use assuming `EventuallyZeroLeakage`. -/
def limitModeLeak (x y : UL U o) : ℝ :=
  limUnder U fun n => P.modeLeak M f (x.rep n) (y.rep n)

namespace EventuallyZeroLeakage

variable [ShearLaws] {P M f} (hf : P.EventuallyZeroLeakage M f U o)
include hf

-- As in Tail/Transfer.
lemma rep (x y : UL U o) :
    Tendsto (fun n => P.modeLeak M f (x.rep n) (y.rep n)) U
      (𝓝 (P.limitModeLeak M f x y)) := by
  obtain ⟨B, hB⟩ := x.lim_rep.bounded
  obtain ⟨C, hC⟩ := y.lim_rep.bounded
  let q n := P.modeLeak M f (x.rep n) (y.rep n)
  have h : ∀ᶠ n in (U : Filter α), q n ∈ Set.Icc 0 (2 * max B C) := by
    unfold EventuallyZeroLeakage at hf
    filter_upwards [hf, hB, hC] with n hn hB hC
    refine ⟨P.modeLeak_nonneg .., (P.modeLeak_lip M f _ _ (o n) (o n)).trans ?_⟩
    rw [hn, zero_add]
    gcongr
  obtain ⟨v, _, hv⟩ := (isCompact_Icc (a := 0) (b := 2 * max B C)).ultrafilter_le_nhds'
    (U.map q) h
  exact tendsto_nhds_limUnder ⟨v, hv⟩

lemma tendsto {x y : UL U o} {u v : α → E A} (hx : UL.Lim u x) (hy : UL.Lim v y) :
    Tendsto (fun n => P.modeLeak M f (u n) (v n)) U (𝓝 (P.limitModeLeak M f x y)) := by
  apply (hf.rep x y).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun n => (P.modeLeak_lipschitz M f).dist_le_mul (x.rep n, y.rep n) (u n, v n)) ?_
  simpa [Prod.dist_eq] using ((x.lim_rep.dist hx).max (y.lim_rep.dist hy)).const_mul 2

lemma nonneg (x y : UL U o) : 0 ≤ P.limitModeLeak M f x y :=
  ge_of_tendsto' (hf.rep x y) fun _ => P.modeLeak_nonneg ..

lemma base : P.limitModeLeak M f (UL.base U o) (UL.base U o) = 0 := by
  refine tendsto_nhds_unique (hf.tendsto UL.lim_base UL.lim_base) (tendsto_const_nhds.congr' ?_)
  exact EventuallyEq.symm hf

lemma lip (x y x' y' : UL U o) :
    P.limitModeLeak M f x y ≤ P.limitModeLeak M f x' y' + 2 * max (dist x x') (dist y y') :=
  le_of_tendsto_of_tendsto' (hf.rep x y) ((hf.rep x' y').add
    (((x.lim_rep.dist x'.lim_rep).max (y.lim_rep.dist y'.lim_rep)).const_mul 2))
    fun _ => P.modeLeak_lip ..

lemma lipschitz :
    LipschitzWith 2 (Function.uncurry (P.limitModeLeak M f (U := U) (o := o))) :=
  two_sided hf.lip

lemma chord (x y x' y' : UL U o) (t : unitInterval) :
    P.limitModeLeak M f (CAT.chord x x' t) (CAT.chord y y' t)
      ≤ (1 - (t : ℝ)) * P.limitModeLeak M f x y + t * P.limitModeLeak M f x' y' :=
  le_of_tendsto_of_tendsto'
    (hf.tendsto (x.lim_rep.chord x'.lim_rep tendsto_const_nhds)
      (y.lim_rep.chord y'.lim_rep tendsto_const_nhds))
    (((hf.rep x y).const_mul _).add ((hf.rep x' y').const_mul _))
    fun _ => P.modeLeak_chord ..

open UL

omit hf [ShearLaws] in
private theorem passage {p : α → Circle → ℝ} {g : Circle → ℝ}
    (hp : ∀ n, Continuous (p n)) (hg : Continuous g)
    (h : ∀ {z : α → Circle} {z₀}, Tendsto z U (𝓝 z₀) →
      Tendsto (fun n => p n (z n)) U (𝓝 (g z₀))) :
    Tendsto (fun n => ∫ z, p n z ∂circleMeasure) U (𝓝 (∫ z, g z ∂circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : ∀ᶠ n in (U : Filter α), ∀ z, dist (p n z) (g z) ≤ ε / 2 := by
    refine compact_test fun z z₀ hz => ?_
    have ht : Tendsto (fun n => p n (z n)) U (𝓝 (g z₀)) :=
      h hz
    exact (ht.dist ((hg.tendsto z₀).comp hz)).eventually
      (ge_mem_nhds (by simpa using half_pos hε))
  filter_upwards [h] with n hn
  rw [dist_eq_norm_sub, ← integral_sub (loop_integrable (hp n)) (loop_integrable hg)]
  refine (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z => ?_)).trans_lt ?_
  · simpa only [← dist_eq_norm_sub] using hn z
  · simpa using half_lt_self hε

omit hf [ShearLaws] in
private theorem pass₂ [Free U]
    {X : α → Type*} [∀ n, MetricSpace (X n)] [∀ n, Space (X n)] [∀ n, WSpace (X n)]
    {b : ∀ n, X n}
    (k : ∀ n, X n → X n → ℝ) (K : UL U b → UL U b → ℝ)
    (cont : ∀ n, Continuous (Function.uncurry (k n)))
    (cont' : Continuous (Function.uncurry K))
    (map : ∀ n (u v : C(Circle, X n)),
      k n (wCenter u) (wCenter v) ≤ ∫ z, k n (u z) (v z) ∂circleMeasure)
    (lim : ∀ {x y : UL U b} {u v}, Lim u x → Lim v y →
      Tendsto (fun n => k n (u n) (v n)) U (𝓝 (K x y)))
    (x y : C(Circle, UL U b)) :
    K (wCenter x) (wCenter y) ≤ ∫ z, K (x z) (y z) ∂circleMeasure := by
  obtain ⟨u, hu⟩ := exists_limC x
  obtain ⟨v, hv⟩ := exists_limC y
  refine le_of_tendsto_of_tendsto' (lim hu.wCenter hv.wCenter) ?_
    (fun n => map n (u n) (v n))
  let g (z : Circle) := K (x z) (y z)
  let p n (z : Circle) := k n (u n z) (v n z)
  have hg : Continuous g := cont'.comp (x.continuous.prodMk y.continuous)
  have hp (n) : Continuous (p n) :=
    (cont n).comp ((u n).continuous.prodMk (v n).continuous)
  change Tendsto (fun n => ∫ z, p n z ∂circleMeasure) _ (𝓝 (∫ z, g z ∂circleMeasure))
  exact passage hp hg fun hz => lim (hu hz) (hv hz)

-- Same integral argument as Tail/Transfer.
lemma wCenter [Free U] (x y : C(Circle, UL U o)) :
    P.limitModeLeak M f (wCenter x) (wCenter y)
      ≤ ∫ z, P.limitModeLeak M f (x z) (y z) ∂circleMeasure :=
  pass₂ (fun _ => P.modeLeak M f) (P.limitModeLeak M f)
    (fun _ => (P.modeLeak_lipschitz M f).continuous) hf.lipschitz.continuous
    (fun _ => P.modeLeak_wCenter M f) hf.tendsto x y

end EventuallyZeroLeakage

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps
