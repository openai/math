module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.PoleGauge

/-!
# Tangential holonomy on a punctured line, II: composition and shuffle

`IsTraverse p x y V`: `V` is a series of iterated integrals from endpoint `x`
to endpoint `y`, possibly tangential. Defined using log frames on the two
slit domains and ordinary paths in between ("anchors"). Independent of
how far one advances to reach the anchors: changing anchors amounts to
composing with ordinary paths on the two sides and gives the very same
set of series.

To get shuffle without analyzing regularized multiple integrals, we use
the freedom to change anchors and to wind as often as we please. Ordinary
holonomies satisfy shuffle. Comparing with ordinary holonomies at nearby
points `z` yields identities involving the log frames `G(z) * exp(w • R)`.
One can change `w` by any multiple of `2πi`, so these become polynomial
identities in `w`. Substitute `w = 0`, then go to the endpoint; the gauge
disappears.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Set Series Topology Filter Tangent

variable {α : Type} [Finite α]

def IsTraverse (p : α ↪ ℂ) (x y : Endpoint ℂ) (V : Words ℂ α) : Prop :=
  ∃ (a : Anchor p x) (b : Anchor p y) (γ : πpath a.z b.z),
    b.hol * V = poleHolonomy p .top γ * a.hol

namespace IsTraverse

variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {V W : Words ℂ α}

theorem at_anchors (h : IsTraverse p x y V) (a : Anchor p x) (b : Anchor p y) :
    ∃ γ : πpath a.z b.z, b.hol * V = poleHolonomy p .top γ * a.hol := by
  obtain ⟨a', b', γ, e⟩ := h
  obtain ⟨α, hα⟩ := a.transport a'
  obtain ⟨β, hβ⟩ := b'.transport b
  refine ⟨(α.trans γ).trans β, ?_⟩
  rw [hβ, mul_assoc, e, hα]
  simp [poleHolonomy, holonomy_trans, mul_assoc]

theorem aug (h : IsTraverse p x y V) : Series.aug V = 1 := by
  obtain ⟨a, b, γ, e⟩ := h
  simpa [poleHolonomy] using congrArg Series.aug e

theorem unit (h : IsTraverse p x y V) : IsUnit V :=
  Series.isUnit_iff.mpr (by simp [h.aug])

theorem mul (h : IsTraverse p y z W) (k : IsTraverse p x y V) :
    IsTraverse p x z (W * V) := by
  obtain ⟨b, c, β, e⟩ := h
  inhabit Anchor p x
  obtain ⟨α, g⟩ := k.at_anchors default b
  refine ⟨_, c, α.trans β, ?_⟩
  rw [← mul_assoc, e, mul_assoc, g]
  rw [poleHolonomy, poleHolonomy, poleHolonomy, holonomy_trans, mul_assoc]

theorem refl (p : α ↪ ℂ) (x : Endpoint ℂ) : IsTraverse p x x 1 := by
  inhabit Anchor p x
  exact ⟨default, default, .refl _, by simp [poleHolonomy]⟩

theorem inverse (h : IsTraverse p x y V) : IsTraverse p y x (Ring.inverse V) := by
  have hu := h.unit
  obtain ⟨a, b, γ, e⟩ := h
  refine ⟨b, a, γ.symm, hu.mul_right_cancel ?_⟩
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, mul_assoc, e, ← mul_assoc]
  simp [poleHolonomy, ← holonomy_trans]

theorem anchors_iff (a : Anchor p x) (b : Anchor p y) :
    IsTraverse p x y V ↔
      ∃ γ : πpath a.z b.z, V = Ring.inverse b.hol * poleHolonomy p .top γ * a.hol := by
  constructor
  · intro h
    obtain ⟨γ, e⟩ := h.at_anchors a b
    exact ⟨γ, by rw [mul_assoc, ← e, ← mul_assoc, Ring.inverse_mul_cancel _ b.unit, one_mul]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨a, b, γ, by rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ b.unit, one_mul]⟩

theorem ordinary_iff (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) :
    IsTraverse p x y V ↔
      ∃ γ : πpath (⟨x.1, hx⟩ : poleDomain p) ⟨y.1, hy⟩, poleHolonomy p .top γ = V := by
  rw [anchors_iff (.ordinary p x hx) (.ordinary p y hy)]
  simp only [Anchor.hol_ordinary, Ring.inverse_one, one_mul, mul_one]
  exact exists_congr (fun _ => eq_comm)

theorem exists_traverse (p : α ↪ ℂ) (x y : Endpoint ℂ) :
    ∃ V, IsTraverse p x y V := by
  inhabit Anchor p x
  inhabit Anchor p y
  exact ⟨_, (anchors_iff default default).mpr ⟨.mk (PathConnectedSpace.somePath _ _), rfl⟩⟩

theorem of_anchors (a : Anchor p x) (b : Anchor p y) (he : a.z = b.z)
    (h : b.hol * V = a.hol) : IsTraverse p x y V := by
  refine ⟨a, b, (.refl b.z : πpath b.z b.z).cast he rfl, ?_⟩
  have h1 {u v : poleDomain p} (e : u = v) :
      poleHolonomy p .top ((.refl v : πpath v v).cast e rfl) = 1 := by
    subst v; simp [poleHolonomy]
  rw [h1, one_mul, h]

theorem anchor (a : Anchor p x) (he : (a.z : ℂ) = y.1) : IsTraverse p x y a.hol :=
  of_anchors a (.ordinary p y (he ▸ a.z.property)) (Subtype.ext he) (by simp)

theorem change_direction (p : α ↪ ℂ) (x y : Endpoint ℂ) (h : x.1 = y.1)
    (d : ℂ) (he : (y.2 : ℂ) = Complex.exp d * x.2) :
    IsTraverse p x y (exp (d • residue p x.1)) := by
  inhabit Anchor p y
  let b : Anchor p y := default
  let a : Anchor p x := ⟨b.z, b.w+d, by rw [h]; exact b.slit_mem, by
    rw [h, Complex.exp_add, mul_assoc, ← he]
    exact b.log_eq⟩
  exact of_anchors a b rfl (by simp [Anchor.hol, a, h, frame_add])

theorem inertia (p : α ↪ ℂ) (x : Endpoint ℂ) (i : α) (hx : x.1 = p i) :
    IsTraverse p x x (exp (tatePeriod • X i)) := by
  rw [← residue_eq_X p x.1 i hx]
  exact change_direction _ _ _ rfl _ (by rw [tatePeriod, Complex.exp_two_pi_mul_I, one_mul])

theorem exp_single (h : IsTraverse p x y V) (i) :
    Complex.exp (V [i]) = Endpoint.gap y (p i) / Endpoint.gap x (p i) := by
  have hv := h.aug
  obtain ⟨a, b, γ, e⟩ := h
  have ee := congrArg (fun f : Words ℂ α => f [i]) e
  simp only [Series.mul_singleton, a.aug_hol, b.aug_hol, hv, poleHolonomy,
    aug_holonomy, mul_one, one_mul] at ee
  rw [holonomy_apply _ _ (by simp)] at ee
  simp only [List.map_cons, List.map_nil] at ee
  rw [eq_sub_of_add_eq ee, Complex.exp_sub, Complex.exp_add,
    exp_single_pole, a.exp_single, b.exp_single]
  have ha := sub_ne_zero.mpr (ne_pole p a.z i)
  have hb := sub_ne_zero.mpr (ne_pole p b.z i)
  have hx := Endpoint.gap_nonzero x (p i)
  have hy := Endpoint.gap_nonzero y (p i)
  field_simp

end IsTraverse

namespace IsShuffle

section
variable {β : Type*}

theorem of_poly {P : Words (Polynomial ℂ) β}
    (h : {z | IsShuffle (Series.map (Polynomial.evalRingHom z) P)}.Infinite)
    (z : ℂ) :
    IsShuffle (Series.map (Polynomial.evalRingHom z) P) := by
  have hP : IsShuffle P := by
    constructor
    · refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      simpa using ht.nil
    · intro u v
      refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      let φ := Polynomial.evalRingHom t
      change φ _ = φ _
      rw [map_shuffleSum, map_mul]
      simp_rw [← map_apply]
      exact ht.shuffle u v
  have e : (Series.map (Polynomial.evalRingHom z) P).get =
      fun l => (Polynomial.evalRingHom z) (P l) :=
    funext (map_apply _ P)
  rw [e]
  exact hP.map _

theorem of_tendsto {T : Type*} {p : Filter T} [p.NeBot] {f : T → Words ℂ β} {g}
    (hf : Tendsto f p (𝓝 g)) (h : ∀ᶠ t in p, IsShuffle (f t)) :
    IsShuffle g := by
  have he := Series.tendsto_iff.mp hf
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (he []) tendsto_const_nhds
    (h.mono (fun _ ht => ht.nil)), fun u v => ?_⟩
  have hs : Tendsto (fun t => shuffleSum (f t) u v) p (𝓝 (shuffleSum g u v)) := by
    unfold shuffleSum
    induction shuffles u v with
    | nil => exact tendsto_const_nhds
    | cons a _ ih =>
      simpa only [List.map_cons, List.sum_cons] using (he a).add ih
  exact tendsto_nhds_unique_of_eventuallyEq hs ((he u).mul (he v))
    (h.mono (fun _ ht => ht.shuffle u v))

end
end IsShuffle

namespace Series

theorem tendsto_inverse_of_aug_one {β R T : Type*} {b : Bound}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {p : Filter T} {f : T → Series R β b} {g}
    (hf : Tendsto f p (𝓝 g)) (ha : ∀ᶠ t in p, aug (f t) = 1) (hg : aug g = 1) :
    Tendsto (fun t => Ring.inverse (f t)) p (𝓝 (Ring.inverse g)) := by
  have hc : ContinuousOn (Ring.inverse : Series R β b → _) {v | aug v = 1} :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_inverse_of_aug_one continuous_subtype_val (fun v => v.prop))
  exact (hc g hg).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, ha⟩)

end Series

namespace IsTraverse

variable {p : α ↪ ℂ} {x y : Endpoint ℂ} {V : Words ℂ α}

private theorem trim_shuffle (h : IsTraverse p x y V) (z v : ℂ)
    (hz : z ∈ slit p x.1) (hv : v ∈ slit p y.1)
    (hi : {w | z-x.1 = Complex.exp w * x.2 ∧ v-y.1 = Complex.exp w * y.2}.Infinite) :
    IsShuffle (gauge p y.1 v * V * Ring.inverse (gauge p x.1 z) : Words ℂ α) := by
  let P : Words (Polynomial ℂ) α :=
    Series.map Polynomial.C (gauge p y.1 v) * expPoly (residue p y.1) *
      Series.map Polynomial.C V * expPoly (-residue p x.1) *
      Series.map Polynomial.C (Ring.inverse (gauge p x.1 z))
  have hi' : {w | IsShuffle (Series.map (Polynomial.evalRingHom w) P)}.Infinite := by
    apply hi.mono
    rintro w ⟨hx, hy⟩
    obtain ⟨γ, e⟩ := h.at_anchors (.ofLog p x z w hz hx) (.ofLog p y v w hv hy)
    change frame p y.1 v w * V = _ * frame p x.1 z w at e
    have he : Series.map (Polynomial.evalRingHom w) P = poleHolonomy p .top γ := by
      simp only [P, map_mul, eval_map_C, eval_expPoly, smul_neg]
      unfold frame at e
      rw [e]
      have hu : IsUnit (Tangent.gauge p x.1 z) :=
        Series.isUnit_iff.mpr (by rw [aug_gauge p x.1 hz]; exact isUnit_one)
      rw [← mul_assoc _ _ (exp _), mul_assoc _ (exp _) (exp _),
        ← exp_add (Commute.refl (w • residue p x.1)).neg_right, add_neg_cancel, exp_zero, mul_one,
        mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rw [mem_ofPred, he]
    exact holonomy_shuffle ..
  simpa [P, eval_map_C] using IsShuffle.of_poly hi' 0

theorem shuffle (h : IsTraverse p x y V) : IsShuffle V := by
  let L := 𝓝[≠] (0 : ℂ)
  let z (x : Endpoint ℂ) (t : ℂ) := x.1 + t * x.2
  let g (x : Endpoint ℂ) (t : ℂ) := Tangent.gauge p x.1 (z x t)
  have hz (x) : Tendsto (z x) L (𝓝 x.1) := by
    have hc : Continuous (z x) := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (show L ≤ _ from nhdsWithin_le_nhds)
  have hs (x) : ∀ᶠ t in L, z x t ∈ slit p x.1 :=
    (hz x).eventually ((isOpen_slit p _).eventually_mem (mem_slit p _))
  have hg (x) : Tendsto (g x) L (𝓝 1) := by
    rw [← gauge_center p x.1]
    exact Series.tendsto_iff.mpr fun l =>
      (analytic_gauge p _ l _ (mem_slit p _)).continuousAt.tendsto.comp (hz x)
  have hf : Tendsto (fun t => g y t * V * Ring.inverse (g x t)) L (𝓝 V) := by
    simpa using ((hg y).mul_const V).mul (tendsto_inverse_of_aug_one (hg x)
      ((hs x).mono fun _ => aug_gauge p x.1) (by simp))
  apply IsShuffle.of_tendsto hf
  have ht : ∀ᶠ t in L, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hs x, hs y, ht] with t hx hy h0
  apply trim_shuffle h (z x t) (z y t) hx hy
  let d (n : ℕ) := Complex.log t + n * tatePeriod
  have hd : Function.Injective d := fun _ _ he =>
    Nat.cast_injective (mul_right_cancel₀ tatePeriod_ne_zero (add_left_cancel he))
  apply (Set.infinite_range_of_injective hd).mono
  rintro _ ⟨n, rfl⟩
  have he : Complex.exp (d n) = t := by
    unfold d
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_nat_mul,
      tatePeriod, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp [z, he]

theorem antipode (h : IsTraverse p x y V) : IsTraverse p y x (Series.antipode V) :=
  h.shuffle.inverse_eq_antipode ▸ h.inverse

end IsTraverse

/-- The rational Betti structure on truncated dR words. -/
def PathRat (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :
    Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (trunc (Bound.le_top _) '' {V | IsTraverse p x y V})

theorem IsTraverse.mem {p : α ↪ ℂ} {x y : Endpoint ℂ} {V}
    (h : IsTraverse p x y V) (n : ℕ) :
    trunc (Bound.le_top _) V ∈ PathRat p x y n :=
  Submodule.subset_span ⟨V, h, rfl⟩

namespace PathRat

variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {n : ℕ} {v : TWords ℂ α n}

theorem le_iff {W : Submodule ℚ (TWords ℂ α n)} :
    PathRat p x y n ≤ W ↔
      ∀ V, IsTraverse p x y V → trunc (Bound.le_top _) V ∈ W := by
  rw [PathRat, Submodule.span_le]
  exact Set.image_subset_iff

@[elab_as_elim] theorem induction {P : TWords ℂ α n → Prop}
    (traverse : ∀ V, IsTraverse p x y V → P (trunc (Bound.le_top _) V))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (hv : v ∈ PathRat p x y n) : P v := by
  let W : Submodule ℚ (TWords ℂ α n) :=
    { carrier := {a | P a}, zero_mem' := zero,
      add_mem' := add _ _, smul_mem' := fun _ _ h => smul _ _ h }
  exact (le_iff (W := W)).mpr traverse hv

theorem mul_mem {w : TWords ℂ α n}
    (hw : w ∈ PathRat p y z n) (hv : v ∈ PathRat p x y n) :
    w * v ∈ PathRat p x z n := by
  refine PathRat.induction ?_ ?_ ?_ ?_ hw
  · intro W hW
    refine PathRat.induction ?_ ?_ ?_ ?_ hv
    · intro V hV
      rw [← map_mul]
      exact (hW.mul hV).mem n
    · simp
    · intro _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro r _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  · simp
  · intro _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · intro r _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem one_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n) :
    (1 : TWords ℂ α n) ∈ PathRat p x x n := by
  simpa using (IsTraverse.refl p x).mem n

theorem antipode_mem (h : v ∈ PathRat p x y n) :
    antipode v ∈ PathRat p y x n := by
  refine PathRat.induction ?_ ?_ ?_ ?_ h
  · intro V hV
    rw [← trunc_antipode]
    exact hV.antipode.mem n
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha

theorem trunc_eq {m : ℕ} (h : Bound.fin n ≤ .fin m) :
    (PathRat p x y m).map ((trunc h).toLinearMap.restrictScalars ℚ) = PathRat p x y n := by
  rw [PathRat, Submodule.map_span, Set.image_image, PathRat]
  congr 2
  exact funext fun _ => trunc_trunc h (Bound.le_top _) _

theorem trunc_mem {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (hv : v ∈ PathRat p x y n) :
    trunc h v ∈ PathRat p x y m := by
  rw [← trunc_eq h]
  exact ⟨v, hv, rfl⟩

def loops (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) : Subalgebra ℚ (TWords ℂ α n) :=
  Submodule.toSubalgebra (PathRat p x x n) (one_mem p x n) (fun _ _ => mul_mem)

@[simp] theorem mem_loops : v ∈ loops p x n ↔ v ∈ PathRat p x x n := Iff.rfl

theorem log_mem (h : v ∈ PathRat p x x n) (hv : aug v = 1) :
    log v ∈ PathRat p x x n := by
  rw [Series.log, univariate_fin, pos_of_aug_one hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (sub_mem (mem_loops.mpr h) (loops p x n).one_mem) _)

theorem exp_mem (h : v ∈ PathRat p x x n) (hv : aug v = 0) :
    exp v ∈ PathRat p x x n := by
  rw [Series.exp, univariate_fin, pos_of_aug_zero hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (mem_loops.mpr h) _)

theorem inertia_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) (i) (hx : x.1 = p i) :
    (tatePeriod • X i : TWords ℂ α n) ∈ PathRat p x x n := by
  have h := (IsTraverse.inertia p x i hx).mem n
  rw [trunc_exp, map_smul, trunc_X] at h
  simpa using log_mem h (by simp)

theorem inverse_mem (h : v ∈ PathRat p x y n) (hv : aug v = 1) :
    Ring.inverse v ∈ PathRat p y x n := by
  obtain ⟨W, hW⟩ := IsTraverse.exists_traverse p y x
  let w : TWords ℂ α n := trunc (Bound.le_top _) W
  have hw : w ∈ PathRat p y x n := hW.mem n
  have e : aug (w * v) = 1 := by simp [w, hv, hW.aug]
  have hu := log_mem (mul_mem hw h) e
  have hm := mul_mem (exp_mem (neg_mem hu) (by simp)) hw
  have he : exp (-log (w * v)) * w = Ring.inverse v := by
    have h1 : IsUnit v := Series.isUnit_iff.mpr (by simp [hv])
    have h2 : IsUnit (w * v) := Series.isUnit_iff.mpr (by simp [e])
    apply h1.mul_right_cancel
    rw [mul_assoc, ← inverse_exp, exp_log e, Ring.inverse_mul_cancel _ h1,
      Ring.inverse_mul_cancel _ h2]
  rwa [he] at hm

theorem ordinary (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) (n) :
    PathRat p x y n = ordinaryRat p ⟨x.1, hx⟩ ⟨y.1, hy⟩ n := by
  unfold PathRat ordinaryRat
  congr 1
  ext
  simp [IsTraverse.ordinary_iff hx hy, poleHolonomy]

theorem at_anchors (a : Anchor p x) (b : Anchor p y) (n) :
    PathRat p x y n = Submodule.span ℚ (range (fun γ : πpath a.z b.z =>
      trunc (Bound.le_top _) (Ring.inverse b.hol) * poleHolonomy p (.fin n) γ *
        trunc (Bound.le_top _) a.hol)) := by
  unfold PathRat
  congr 1
  ext
  simp [IsTraverse.anchors_iff a b, poleHolonomy]

end PathRat

open MixedTate

variable [DecidableEq α]

theorem exists_pathMatrix [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    ∃ P, IsWordMatrix (PathRat p x y n) P := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Anchor p x))
  obtain ⟨b⟩ := (inferInstance : Nonempty (Anchor p y))
  rw [PathRat.at_anchors a b n]
  exact exists_adjusted_matrix p _ _ _ _ (by simp) (by simp)

open Classical in
/-- Some triangular period matrix for the words. We prescribe the span,
not individual columns. Specification: `pathMatrix_spec`. -/
def pathMatrix (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) : TMatrix (Word α n) where
  deg w := w.val.length
  P := if h : ∃ P, IsWordMatrix (PathRat p x y n) P then h.choose.P
    else gradeUnit (fun w => w.val.length) tatePeriodUnit
  triangular := by
    split
    · next h =>
        rw [← funext h.choose_spec.deg]
        exact h.choose.triangular
    · exact TriDeg.grade tatePeriodUnit

@[simp] theorem pathMatrix_deg (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) (w) :
    (pathMatrix p x y n).deg w = w.val.length := rfl

theorem pathMatrix_spec [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    IsWordMatrix (PathRat p x y n) (pathMatrix p x y n) := by
  have h := exists_pathMatrix p x y n
  have he : pathMatrix p x y n = h.choose := by
    exact TMatrix.ext (funext h.choose_spec.deg).symm (dite_eq_left h)
  rw [he]
  exact h.choose_spec

end OAI.NumberTheory.Transcendence.Curves
