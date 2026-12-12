module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedIsometries
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation

/-!
# Priced Books preserved by completion of directed union

The price passage to completion adapts
`Schanuel.Circuit.Stabilization` (Profile);
see its credits. Here working in any complete Flight.Port.
Also WOrder inherited.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open Filter
open scoped Topology NNReal
open OAI.NumberTheory.Transcendence.Schanuel
open ShiftedLattice CAT

/-- Book-preserving, up to an additive constant in volume. -/
structure Bills {Y Z : Type*} [Lattice Y] [Book Y] [Lattice Z] [Book Z]
    (f : Y → Z) (c : ℝ := 0) : Prop where
  price (y : Y) : vol (f y) = vol y + c
  lift_sup (x y : Y) : f (x ⊔ y) = f x ⊔ f y
  lift_inf (x y : Y) : f (x ⊓ y) = f x ⊓ f y
  lift_shift (x : Y) (s : ℝ) : f (shift x s) = shift (f x) s

namespace Bills

variable {Y Z : Type*} [Lattice Y] [Book Y] [Lattice Z] [Book Z] {f : Y → Z}

lemma mkZero (v : ∀ y, vol (f y) = vol y)
    (j : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (m : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (s : ∀ x t, f (shift x t) = shift (f x) t) :
    Bills f := ⟨by simp only [v, add_zero, implies_true], j, m, s⟩

lemma price_zero (h : Bills f) (y : Y) : vol (f y) = vol y := by rw [h.price, add_zero]

variable {c : ℝ} (h : Bills f c)
include h

lemma gap_eq (x y : Y) : gap (f x) (f y) = gap x y := by
  rw [gap, ← h.lift_sup, h.price, h.price, add_sub_add_right_eq_sub, gap]

lemma le_iff {x y : Y} : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_le_zero, h.gap_eq, gap_le_zero]

lemma call_eq (x y : Y) (s : ℝ) : call (f x) (f y) s = call x y s := by
  rw [call, ← h.lift_shift, h.gap_eq, call]

lemma strip_iff {x y : Y} {s : ℝ} : Strip (f x) (f y) s ↔ Strip x y s := by
  simp only [Strip, ← h.lift_shift, h.le_iff]

lemma lift_clip (x y : Y) (s : ℝ) : f (clip x y s) = clip (f x) (f y) s := by
  simp only [clip, h.lift_sup, h.lift_inf, h.lift_shift]

lemma iso [MetricSpace Y] [MetricSpace Z] [Priced Y] [Priced Z] : Isometry f := by
  apply Isometry.of_dist_eq
  intro x y
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Priced.dist_sq, Priced.dist_sq]
  simp only [h.call_eq]

end Bills

namespace Flight

variable {ι : Type*} [Preorder ι]

def stationary (Z : Type*) [MetricSpace Z] : Flight (fun _ : ι => Z) where
  hop _ := id
  iso _ := isometry_id
  chain _ _ _ := rfl

def stationaryPort [Nonempty ι] (Z : Type*) [MetricSpace Z] :
    (stationary (ι := ι) Z).Port Z where
  land _ := id
  iso _ := isometry_id
  compat _ _ := rfl
  dense := fun z => subset_closure ⟨Classical.ofNonempty, z, rfl⟩

variable {X : ι → Type*} [∀ i, MetricSpace (X i)] {F : Flight X}
  {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

theorem Port.exists_lift [IsDirectedOrder ι] [CompleteSpace Z]
    (P : F.Port Y) (f : ∀ i, X i → Z) (K : ℝ≥0)
    (cf : F.Compat f) (lf : ∀ i, LipschitzWith K (f i)) :
    ∃ g : Y → Z, Continuous g ∧ ∀ i x, g (P i x) = f i x :=
  ⟨_, (P.lipschitz_lift cf lf).continuous, P.lift_land cf lf⟩

variable [∀ i, Lattice (X i)] [∀ i, Book (X i)]

def Trades (F : Flight X) : Prop := ∀ {i j : ι} (h : i ≤ j), Bills (F.hop h)

namespace Port

variable [IsDirectedOrder ι] [∀ i, Priced (X i)] (P : F.Port Y)

private lemma lat [CompleteSpace Y] (t : F.Trades) :
    ∃ _ : Lattice Y, TopologicalLattice Y ∧
      (∀ i x y, P i (x ⊔ y) = P i x ⊔ P i y) ∧
      (∀ i x y, P i (x ⊓ y) = P i x ⊓ P i y) := by
  obtain ⟨J, cJ, J'⟩ := (P.prod P).exists_lift (fun i p => P i (p.1 ⊔ p.2)) (1*2)
    (fun h p => (congrArg _ ((t h).lift_sup _ _).symm).trans (P.compat h _))
    (fun i => (P.iso i).lipschitzWith.comp lipschitz_sup)
  obtain ⟨M, cM, M'⟩ := (P.prod P).exists_lift (fun i p => P i (p.1 ⊓ p.2)) (1*2)
    (fun h p => (congrArg _ ((t h).lift_inf _ _).symm).trans (P.compat h _))
    (fun i => (P.iso i).lipschitzWith.comp lipschitz_inf)
  let : Max Y := ⟨fun x y => J (x,y)⟩
  let : Min Y := ⟨fun x y => M (x,y)⟩
  have j i x y : P i x ⊔ P i y = P i (x ⊔ y) := J' i (x, y)
  have m i x y : P i x ⊓ P i y = P i (x ⊓ y) := M' i (x, y)
  refine ⟨.mk' ?_ ?_ ?_ ?_ ?_ ?_, ?_, fun _ _ _ => (j ..).symm, fun _ _ _ => (m ..).symm⟩
  · exact fun x y => P.induction₂ (isClosed_eq cJ (cJ.comp continuous_swap))
      (by intros; rw [j, j, sup_comm]) x y
  · exact fun x y z => P.induction₃ (isClosed_eq
      (cJ.comp ((cJ.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))
      (cJ.comp (continuous_fst.prodMk (cJ.comp continuous_snd))))
      (by intros; simp only [j, sup_assoc]) x y z
  · exact fun x y => P.induction₂ (isClosed_eq cM (cM.comp continuous_swap))
      (by intros; rw [m, m, inf_comm]) x y
  · exact fun x y z => P.induction₃ (isClosed_eq
      (cM.comp ((cM.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd))
      (cM.comp (continuous_fst.prodMk (cM.comp continuous_snd))))
      (by intros; simp only [m, inf_assoc]) x y z
  · exact fun x y => P.induction₂ (isClosed_eq (cJ.comp (continuous_fst.prodMk cM))
      continuous_fst) (by intros; rw [m, j, sup_inf_self]) x y
  · exact fun x y => P.induction₂ (isClosed_eq (cM.comp (continuous_fst.prodMk cJ))
      continuous_fst) (by intros; rw [j, m, inf_sup_self]) x y
  · exact @TopologicalLattice.mk _ (_) (_) ⟨cM⟩ ⟨cJ⟩

-- Extend distance-via-tails and tail-difference, then deduce strict monotonicity of volume.
private theorem quote [Lattice Y] [TopologicalLattice Y]
    (j : ∀ i x y, P i (x ⊔ y) = P i x ⊔ P i y)
    {V : Y → ℝ} {S : Y × ℝ → Y} (cV : Continuous V) (cS : Continuous S)
    (v : ∀ i x, V (P i x) = vol x) (s : ∀ i x t, S (P i x, t) = P i (shift x t)) :
    StrictMono V ∧ ∃ T : Y → Y → ℝ → ℝ,
      (∀ x y a b, T x y a ^ 2 - T x y b ^ 2 = 2 *
        ∫ t in a..b, V (y ⊔ S (x,t)) - V (S (x,t))) ∧
      (∀ x y, Tendsto (T x y) atTop (𝓝 0)) ∧
      (∀ x y, dist x y ^ 2 = T x y 0 ^ 2 + T y x 0 ^ 2) := by
  let T x y t := dist (S (x,t)) (S (x,t) ⊔ y)
  let C x y t := V (y ⊔ S (x,t)) - V (S (x,t))
  have tp i x y t : T (P i x) (P i y) t = tail x y t := by
    dsimp only [T]
    rw [s, ← j, (P.iso i).dist_eq, ← tail_zero_eq_dist_sup, tail_shift_left, zero_add]
  have cp i x y t : C (P i x) (P i y) t = call x y t := by
    simp only [C, s, ← j, v, call, gap]
  have sub x y a b : T x y a ^ 2 - T x y b ^ 2 = 2 * ∫ t in a..b, C x y t := by
    refine P.induction₂ (isClosed_eq (by unfold T; fun_prop) ?_) ?_ x y
    · refine continuous_const.mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
      unfold Function.uncurry C
      fun_prop
    · intro i x y
      simp only [tp, cp]
      exact tail_sq_sub ..
  have d x y : dist x y ^ 2 = T x y 0 ^ 2 + T y x 0 ^ 2 := by
    refine P.induction₂ (isClosed_eq (by fun_prop) (by unfold T; fun_prop)) ?_ x y
    intro i x y
    rw [(P.iso i).dist_eq, tp, tp, dist_sq_tail]
  have est (p q : Y × Y) t :
      dist (T p.1 p.2 t) (T q.1 q.2 t) ≤ 2 * dist p q := by
    refine (P.prod P).induction₂ (isClosed_le (by unfold T; fun_prop) (by fun_prop)) ?_ p q
    intro i r u
    rw [((P.prod P).iso i).dist_eq]
    change dist (T (P i _) (P i _) _) (T (P i _) (P i _) _) ≤ _
    rw [tp, tp, two_mul, Prod.dist_eq]
    refine (dist_tail_le ..).trans ?_
    rw [dist_self, add_zero]
    exact add_le_add (le_max_left ..) (le_max_right ..)
  have decay x y : Tendsto (T x y) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε h
    obtain ⟨i, r, hr⟩ := (P.prod P).approx (x,y) (show 0 < ε/4 by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (tendsto_tail r.1 r.2) (ε/2) (by positivity)]
      with t ht
    rw [← tp] at ht
    refine (dist_triangle _ (T (P i r.1) (P i r.2) t) _).trans_lt ?_
    refine (add_lt_add_of_le_of_lt (est (x,y) ((P.prod P) i r) t) ht).trans ?_
    linarith only [hr]
  refine ⟨?_, T, sub, decay, d⟩
  have zero x y (h : C x y 0 ≤ 0) : T x y 0 ^ 2 = 0 := by
    have hc t (ht : 0 ≤ t) : C x y t = 0 := by
      refine le_antisymm (le_trans ?_ h) ?_
      · exact P.induction₂ (isClosed_le (by unfold C; fun_prop) (by unfold C; fun_prop))
          (by intros; rw [cp, cp]; exact call_anti _ _ ht) x y
      · exact P.induction₂ (isClosed_le continuous_const (by unfold C; fun_prop))
          (by intros; rw [cp]; exact call_nonneg ..) x y
    have tend := (decay x y).pow 2
    rw [zero_pow (by decide)] at tend
    refine tendsto_nhds_unique tendsto_const_nhds (tend.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have he : Set.EqOn (C x y) (fun _ => 0) (Set.uIcc 0 t) := by
      rw [Set.uIcc_of_le ht]
      exact fun _ hm => hc _ hm.1
    symm
    rw [← sub_eq_zero, sub, intervalIntegral.integral_congr he,
      intervalIntegral.integral_zero, mul_zero]
  have sz x : S (x,0) = x :=
    P.induction (isClosed_eq (by fun_prop) continuous_id) (by intros; rw [s, shift_zero]) x
  intro x y h
  by_contra! hy
  have h₁ := zero x y (by
    dsimp only [C]
    rw [sz, sup_eq_left.mpr h.le]
    exact sub_nonpos.mpr hy)
  have h₂ := zero y x (by
    dsimp only [C]
    rw [sz, sup_eq_right.mpr h.le, sub_self])
  apply h.ne
  rw [← dist_eq_zero, ← sq_eq_zero_iff, d, h₁, h₂, add_zero]

theorem books [CompleteSpace Y] [Nonempty ι] (t : F.Trades) :
    ∃ _ : Lattice Y, ∃ _ : Book Y, Priced Y ∧ ∀ i, Bills (P i) := by
  obtain ⟨L, tl, j, m⟩ := P.lat t
  obtain ⟨V, cV, v⟩ := P.exists_lift (fun _ => vol) 1
    (fun h => (t h).price_zero) (fun _ => lipschitz_vol)
  obtain ⟨S, cS, s'⟩ := (P.prod (stationaryPort ℝ)).exists_lift
    (fun i p => P i (shift p.1 p.2)) (1*2)
    (fun h p => (congrArg _ ((t h).lift_shift ..).symm).trans (P.compat h _))
    (fun i => (P.iso i).lipschitzWith.comp lipschitz_shift)
  have s i x a : S (P i x,a) = P i (shift x a) := s' i (x,a)
  obtain ⟨strict, T, diff, lim, d⟩ := P.quote j cV cS v s
  have sv x a : V (S (x,a)) = V x + a := P.induction
    (isClosed_eq (by fun_prop) (by fun_prop))
    (by intros; rw [s, v, v, vol_shift]) x
  let : Book Y := {
    vol := V
    vol_strictMono := strict
    vol_sup_add_vol_inf x y := P.induction₂ (isClosed_eq (by fun_prop) (by fun_prop))
      (by intros; rw [← j, ← m, v, v, v, v, vol_sup_add_vol_inf]) x y
    shift x a := S (x,a)
    shift_zero x := P.induction (isClosed_eq (by fun_prop) continuous_id)
      (by intros; rw [s, shift_zero]) x
    shift_shift x a b := P.induction (isClosed_eq (by fun_prop) (by fun_prop))
      (by intros; rw [s, s, s, shift_shift]) x
    shift_mono_left a x y h := by
      have sup : S (x,a) ⊔ S (y,a) = S (x ⊔ y,a) := P.induction₂
        (isClosed_eq (by fun_prop) (by fun_prop))
        (by intros; rw [← j, s, s, s, ← j, shift_sup]) x y
      rw [sup_eq_right.mpr h] at sup
      exact sup_eq_right.mp sup
    shift_mono_right x a b h := by
      apply sup_eq_right.mp
      refine P.induction (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x
      intro i x
      dsimp only
      rw [s, s, ← j, sup_eq_right.mpr (shift_mono_right _ h)]
    vol_shift_sub _ _ _ := by rw [sv, sv, add_sub_add_right_eq_sub]
    vol_shift := sv
  }
  exact ⟨_, inferInstance, Priced.mk' T diff lim d,
    fun i => .mkZero (v i) (j i) (m i) (fun x a => (s i x a).symm)⟩

theorem wOrder [∀ i, Space (X i)] [Space Y] [∀ i, WSpace (X i)] [WSpace Y]
    [Lattice Y] [Book Y] [Priced Y] [∀ i, WOrder (X i)]
    (w : ∀ i, WMap (P i)) (b : ∀ i, Bills (P i)) : WOrder Y where
  wCenter_mono {u v} h := by
    have : TopologicalLattice Y := ShiftedLattice.topologicalLattice
    have : ∀ i, TopologicalLattice (X i) := fun _ => ShiftedLattice.topologicalLattice
    have : OrderClosedTopology Y :=
      ⟨by simp only [← sup_eq_right]; exact isClosed_eq continuous_sup continuous_snd⟩
    have c : Continuous fun p : C(Circle,Y) × C(Circle,Y) => p.1 ⊔ p.2 :=
      ContinuousMap.continuous_of_continuous_uncurry _
        ((continuous_fst.fst.eval continuous_snd).sup (continuous_fst.snd.eval continuous_snd))
    have step : wCenter u ≤ wCenter (u ⊔ v) := by
      refine (P.maps Circle).induction₂
        (isClosed_le (continuous_wCenter.comp continuous_fst)
          (continuous_wCenter.comp c)) ?_ u v
      intro i x y
      rw [← (w i).map x _ (fun _ => rfl),
        ← (w i).map (x ⊔ y) _ (fun _ => (b i).lift_sup ..), (b i).le_iff]
      exact wCenter_mono (fun _ => le_sup_left)
    have eq : u ⊔ v = v := ContinuousMap.ext fun z => sup_eq_right.mpr (h z)
    rwa [eq] at step

omit [∀ i, Priced (X i)] in
lemma bills [Lattice Y] [Book Y] [Priced Y] [Lattice Z] [Book Z] [Priced Z]
    (b : ∀ i, Bills (P i)) {f : Y → Z} {c : ℝ}
    (cf : Continuous f) (h : ∀ i, Bills (fun x => f (P i x)) c) : Bills f c := by
  have : TopologicalLattice Y := ShiftedLattice.topologicalLattice
  have : TopologicalLattice Z := ShiftedLattice.topologicalLattice
  constructor
  · intro y
    refine P.induction (isClosed_eq (by fun_prop) (by fun_prop)) ?_ y
    intro i x
    rw [(b i).price_zero]
    exact (h i).price x
  · intro x y
    refine P.induction₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro i x y
    rw [← (b i).lift_sup]
    exact (h i).lift_sup x y
  · intro x y
    refine P.induction₂ (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro i x y
    rw [← (b i).lift_inf]
    exact (h i).lift_inf x y
  · intro x s
    refine P.induction (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x
    intro i x
    rw [← (b i).lift_shift]
    exact (h i).lift_shift x s

end Port
end Flight

namespace Bills

variable {X Y Z : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y] [Lattice Z] [Book Z]

lemma after {g : Y → Z} {f : X → Y} {c : ℝ} (hg : Bills g) (hf : Bills f c) :
    Bills (fun x => g (f x)) c where
  price x := (hg.price_zero _).trans (hf.price x)
  lift_sup x y := by rw [hf.lift_sup, hg.lift_sup]
  lift_inf x y := by rw [hf.lift_inf, hg.lift_inf]
  lift_shift x s := by rw [hf.lift_shift, hg.lift_shift]

lemma closed {T : Type*} [TopologicalSpace T] [MetricSpace Y] [Priced Y]
    {f : T → X → Y} {c : T → ℝ} (hf : ∀ x, Continuous fun t => f t x)
    (hc : Continuous c) : IsClosed {t | Bills (f t) (c t)} := by
  have : TopologicalLattice Y := ShiftedLattice.topologicalLattice
  apply isClosed_of_closure_subset
  intro t ht
  have test (p : T → Prop) (cl : IsClosed {u | p u}) (h : ∀ u, Bills (f u) (c u) → p u) :
      p t := closure_minimal (fun {u} => h u) cl ht
  constructor
  · intro x
    exact test _ (isClosed_eq (continuous_vol.comp (hf x))
      (continuous_const.add hc)) (fun u h => h.price x)
  · intro x y
    exact test _ (isClosed_eq (hf _) ((hf x).sup (hf y))) (fun u h => h.lift_sup x y)
  · intro x y
    exact test _ (isClosed_eq (hf _) ((hf x).inf (hf y))) (fun u h => h.lift_inf x y)
  · intro x s
    exact test _ (isClosed_eq (hf _) (continuous_shift_comp (hf x) continuous_const))
      (fun u h => h.lift_shift x s)

end Bills
end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
