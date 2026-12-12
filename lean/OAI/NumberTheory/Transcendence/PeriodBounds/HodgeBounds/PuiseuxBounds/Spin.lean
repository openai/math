module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Bias
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift

/-!
# Motion on the base

Lift uniquely in the movement coordinate. Includes comparison
* with the chosen gx in two variables (uniqueness via all diagonals);
* with holomorphic disks (Taylor series);
* with Galois conjugates (yielding number field).

Builds especially on Curves.Taylor, Shared.TaylorSeries,
and CompositeHeights.Hold. Also some adaptation from WalkProof
(the step assigning the coordinate).

Notation: `Spin` is univariate motion, in power series.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open VolumeComparison MarkedSystems LaurentSeries

variable {A R V : Type} [CommRing A] [CommRing R] [CommRing V]
  {m : Option (Sheet A)}

public lemma map_move {x y : A →+* R} {z}
    (h : Sheet.Moves m x y z) (i : R →+* V) :
    Sheet.Moves m (i.comp x) (i.comp y) (i z) := by
  cases m
  · exact congrArg (i.comp ·) h
  refine ⟨fun c => congrArg i (h.1 c), ?_⟩
  rw [RingHom.comp_apply, h.2, map_add, RingHom.comp_apply]

open PowerSeries

/-- Univariate motion. -/
public structure Spin (m : Option (Sheet A)) (b : A →+* R) (z : R⟦X⟧)
    (α : A →+* R⟦X⟧) : Prop where
  moves : Sheet.Moves m (C.comp b) α z
  const (a : A) : constantCoeff (α a) = b a

variable {b : A →+* R} {z : R⟦X⟧} {α β : A →+* R⟦X⟧}

public lemma Spin.unique (h : Spin m b z α) (h' : Spin m b z β) : α = β := by
  cases m with
  | none => exact h.moves.trans h'.moves.symm
  | some s =>
    let := s.ψ.toAlgebra
    have : Algebra.Etale (Polynomial s.R) A := s.et
    have e : α.comp s.ψ = β.comp s.ψ := Polynomial.ringHom_ext
      (fun c => (h.moves.1 c).trans (h'.moves.1 c).symm)
      (h.moves.2.trans h'.moves.2.symm)
    exact Curves.Taylor.ext (Polynomial s.R)
      (DFunLike.congr_fun e)
      (fun a => (h.const a).trans (h'.const a).symm)

public theorem spin_exists (m : Option (Sheet A)) (b : A →+* R) (hz : constantCoeff z = 0) :
    ∃ α, Spin m b z α := by
  cases m with
  | none => exact ⟨C.comp b, rfl, fun _ => constantCoeff_C _⟩
  | some s =>
    let := s.ψ.toAlgebra
    have : Algebra.Etale (Polynomial s.R) A := s.et
    let x := C.comp b
    let f := Polynomial.eval₂RingHom ((x.comp s.ψ).comp Polynomial.C) (x s.s + z)
    have e : constantCoeff.comp f = b.comp s.ψ := by
      refine Polynomial.ringHom_ext ?_ ?_ <;> simp [f, x, hz, Sheet.s]
    obtain ⟨α, ha, co⟩ := Curves.Taylor.exists_lift f b (DFunLike.congr_fun e)
    exact ⟨α, ⟨fun c => (ha (Polynomial.C c)).trans (by simp [f,x]),
      (ha Polynomial.X).trans (by simp [f,x])⟩, co⟩

public lemma Spin.natural (h : Spin m b z α) (σ : R →+* V)
    (i : R⟦X⟧ →+* V⟦X⟧) (hi : ∀ c, i (C c) = C (σ c))
    (hc : ∀ f, constantCoeff (i f) = σ (constantCoeff f)) :
    Spin m (σ.comp b) (i z) (i.comp α) := by
  have e : C.comp (σ.comp b) = i.comp (C.comp b) := by ext a; simp [hi]
  exact ⟨by rw [e]; exact map_move h.moves i, fun a => by simp [hc,h.const]⟩

public lemma Spin.map (h : Spin m b z α) (σ : R →+* V) :
    Spin m (σ.comp b) (PowerSeries.map σ z) ((PowerSeries.map σ).comp α) :=
  h.natural σ _ (by simp) (fun _ => by simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map])

public def spin (m : Option (Sheet A)) (b : A →+* R) : A →+* R⟦X⟧ :=
  (spin_exists m b constantCoeff_X).choose

public lemma spin_spec (m : Option (Sheet A)) (b : A →+* R) : Spin m b X (spin m b) :=
  (spin_exists m b constantCoeff_X).choose_spec

/-- Power series into Laurent series. -/
@[expose] public def ladle : R⟦X⟧ →+* R⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ R

public lemma ladle_C (c : R) : ladle (C c) = HahnSeries.C c := coe_C _

public lemma ladle_X : ladle (R := R) X = HahnSeries.single 1 1 := coe_X

public lemma coeff_ladle (f : R⟦X⟧) (i : ℕ) :
    (ladle f).coeff i = coeff i f := by
  simp [ladle]

public lemma ladle_injective : Function.Injective (ladle (R := R)) := by
  intro f g h
  ext i
  rw [← coeff_ladle, h, coeff_ladle]

-- Tiny factorization helper (as elsewhere, e.g. also Deep.Relative.Witness).
public lemma weaves {i : R →+* V} (hi : Function.Injective i)
    {x : A →+* V} (h : ∀ a, ∃ y, i y = x a) : ∃ y, x = i.comp y := by
  choose y hy using h
  exact ⟨{
    toFun := y
    map_zero' := hi (by simp [hy])
    map_one' := hi (by simp [hy])
    map_add' _ _ := hi (by simp [hy])
    map_mul' _ _ := hi (by simp [hy])
  }, RingHom.ext fun a => (hy a).symm⟩

/-- Identifying a Laurent map with a power series motion. -/
public lemma Spin.recognizes (h : Spin m b z α) (f : A →+* R⸨X⸩)
    (hm : Sheet.Moves m (HahnSeries.C.comp b) f (ladle z))
    (hc : ∀ a, (f a).HasOrder 0 ∧ (f a).coeff 0 = b a) :
    f = ladle.comp α := by
  obtain ⟨β, rfl⟩ : ∃ β, f = ladle.comp β := by
    have hit a : ∃ x, ladle x = f a := (hc a).1.exists_coe_eq
    exact weaves ladle_injective hit
  congr 1
  symm
  apply h.unique
  refine ⟨?_, fun a => ?_⟩
  · cases m
    · exact RingHom.ext fun a => ladle_injective (by
        rw [RingHom.comp_apply, ladle_C]; exact DFunLike.congr_fun hm a)
    · refine ⟨fun c => ladle_injective ?_, ladle_injective ?_⟩
      · rw [RingHom.comp_apply, ladle_C]; exact hm.1 c
      · rw [map_add, RingHom.comp_apply, ladle_C]; exact hm.2
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_ladle]
  exact (hc a).2

variable {b : A →+* qbar} -- previous b polymorphic
  {g : A →+* Puiseux Bool qbar}

/-- The chosen bias direction obeys the univariate prescription. -/
public lemma Motion.bias_eq {K : Type} [NormedField K]
    (h : Motion m b g)
    (σ : qbar →+* K) (e : ℕ+) (u : Kˣ)
    {z : K⟦X⟧} (hz : ladle z = HahnSeries.single (e.val : ℤ) (u:K))
    {a : A →+* K⟦X⟧} (ha : Spin m (σ.comp b) z a) :
    (bias σ e u).comp g = ladle.comp a := by
  refine ha.recognizes _ ?_ (fun x => ?_)
  · have hw := map_move h.moves (bias σ e u)
    have eq : (bias σ e u).comp (HahnSeries.C.comp b) =
        HahnSeries.C.comp (σ.comp b) := RingHom.ext fun _ => bias_C ..
    rw [eq, bias_single] at hw
    rw [hz]
    simpa [pair, grain] using hw
  · obtain ⟨h1,h2⟩ := bias_regular σ e u (g x) (fun i hi => by
      rintro (_ | _)
      exact (h.support x i hi).2.symm.le
      exact (h.support x i hi).1)
    exact ⟨h1, h2.trans (congrArg σ (h.coeff_zero x))⟩

public lemma Motion.unique {g'} (h : Motion m b g) (h' : Motion m b g') : g = g' := by
  let σ := qbar.val.toRingHom
  apply RingHom.ext
  intro x
  rw [← sub_eq_zero]
  apply HahnSeries.ext; funext i
  apply σ.injective
  rw [HahnSeries.coeff_zero, map_zero, ← norm_le_zero_iff]
  refine bias_cauchy σ 1 _ Curves.DiskEstimates.complex_averaging i (fun u _ => ?_)
  obtain ⟨a,ha⟩ := spin_exists m (σ.comp b) (z := C (u:ℂ) * X) (by simp)
  have hz : ladle (C (u:ℂ) * X) = HahnSeries.single (((1:ℕ+).val : ℤ)) (u:ℂ) := by
    simp [ladle_C, ladle_X, HahnSeries.single_mul_single]
  have eq : bias σ 1 u (g x) = bias σ 1 u (g' x) :=
    DFunLike.congr_fun ((h.bias_eq σ 1 u hz ha).trans (h'.bias_eq σ 1 u hz ha).symm) x
  simp [eq]

@[expose] public def forward : R⟦X⟧ →+* Puiseux Bool R :=
  (Puiseux.laurent true).comp ladle

public lemma coeff_forward (f : R⟦X⟧) (i : ℕ) :
    (forward f).coeff (Pi.single true (i : ℤ)) = coeff i f :=
  (Puiseux.coeff_laurent ..).trans (coeff_ladle ..)

lemma forward_C (c : R) : forward (C c) = HahnSeries.C c := by
  rw [forward, RingHom.comp_apply, ladle_C, Puiseux.laurent_C]

lemma forward_X :
    forward (R := R) X = HahnSeries.single (pair 1 0) 1 := by
  rw [forward, RingHom.comp_apply, ladle_X, Puiseux.laurent_single]
  have : Pi.single true (1:ℤ) = pair 1 0 := by ext (_|_) <;> simp [pair]
  rw [this]

lemma forward_support (f : R⟦X⟧) {i} (hi : i ∈ (forward f).support) :
    0 ≤ i true ∧ i false = 0 := by
  have h : i ∈ Set.range (Pi.single true) :=
    by_contra fun k => hi (Puiseux.coeff_laurent_off _ _ k)
  obtain ⟨j, rfl⟩ := h
  simp
  apply (hasOrder_coe f).le
  exact fun e => hi ((Puiseux.coeff_laurent ..).trans e)

lemma spin_motion (m : Option (Sheet A)) (b : A →+* qbar) :
    Motion m b (forward.comp (spin m b)) where
  moves := by
    have := map_move (spin_spec m b).moves forward
    rwa [show forward.comp (C.comp b) = HahnSeries.C.comp b from
      RingHom.ext fun _ => forward_C _, forward_X] at this
  coeff_zero x := by
    simpa using (coeff_forward (spin m b x) 0).trans (by simpa using (spin_spec m b).const x)
  support _ _ := forward_support _

public lemma gx_motion (m : Option (Sheet A)) (b : A →+* qbar) :
    Motion m b (gx m b) := by
  have ex : ∃ g, Motion m b g := ⟨_, spin_motion m b⟩
  rw [gx, dite_eq_left ex]
  exact ex.choose_spec

public lemma gx_eq (m : Option (Sheet A)) (b : A →+* qbar) :
    gx m b = forward.comp (spin m b) :=
  (gx_motion m b).unique (spin_motion m b)

public lemma gx_still (b : A →+* qbar) :
    gx none b = HahnSeries.C.comp b :=
  (gx_motion none b).moves

public lemma gx_algebraic [Algebra ℚ A] (m : Option (Sheet A)) (b : A →+* qbar)
    {x : A} (h : IsAlgebraic ℚ x) : gx m b x = HahnSeries.C (b x) := by
  have ag : IsIntegral qbar (spin m b x) :=
    (h.isIntegral.map ((spin m b).toRatAlgHom)).tower_top
  let E := integralClosure qbar qbar⟦X⟧
  obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := qbar)).2
    (⟨_, ag⟩ : E)
  have cmp : C y = spin m b x := congrArg Subtype.val hy
  have eq : y = b x := by rw [← constantCoeff_C y, cmp, (spin_spec m b).const]
  rw [gx_eq, RingHom.comp_apply, ← cmp, eq, forward_C]

lemma gx_up (m : Option (Sheet A)) (b : A →+* qbar) (σ : qbar →+* qbar) :
    gx m (σ.comp b) = (Puiseux.up σ).comp (gx m b) := by
  have h := gx_motion m b
  refine (gx_motion _ _).unique ⟨?_, fun x => ?_, fun x => ?_⟩
  · have := map_move h.moves (Puiseux.up σ)
    rwa [show (Puiseux.up σ).comp (HahnSeries.C.comp b) = HahnSeries.C.comp (σ.comp b)
      from RingHom.ext fun _ => Puiseux.up_C .., Puiseux.up_single, map_one] at this
  · exact congrArg σ (h.coeff_zero x)
  · rw [RingHom.comp_apply, Puiseux.support_up]; exact h.support x

public lemma gx_nf [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    (m : Option (Sheet A)) (b : A →+* qbar) : NF (gx m b) := by
  let f : A →ₐ[ℚ] qbar := b.toRatAlgHom
  have : Algebra.FiniteType ℚ f.range :=
    .of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have : Algebra.IsIntegral ℚ f.range := .of_injective f.range.val Subtype.val_injective
  have : Module.Finite ℚ f.range := Algebra.IsIntegral.finite
  refine CompositeHeights.nf_of_finite _ ((Set.finite_range (fun i : f.range →ₐ[ℚ] qbar =>
    gx m (i.comp f.rangeRestrict).toRingHom)).subset ?_)
  rintro _ ⟨σ, rfl⟩
  exact ⟨σ.toAlgHom.comp f.range.val, gx_up m b σ.toRingEquiv.toRingHom⟩

open Filter _root_.Topology

public lemma gx_disk
    {σ : qbar →+* ℂ} {a : ℝ} {y : ℂ → A →+* ℂ}
    (h : Disk m (σ.comp b) a y) {s : ℂ} (hs : ‖s‖ < a) (z : ℂ) (x : A) :
    Puiseux.Absolute σ (pair s z) (gx m b x) ∧ Puiseux.eval σ (pair s z) (gx m b x) = y s x := by
  have diff r : DifferentiableOn ℂ (fun t => y t r) (Metric.ball 0 a) :=
    fun _ ht => (h.diff r (by simpa using ht)).differentiableWithinAt
  have nb := Metric.ball_mem_nhds (0 : ℂ) h.pos
  let jets := (taylorSeriesHom 0).toRingHom.comp
    ((RingHom.pi y).codRestrict (analyticAtSubalgebra 0) (fun r => (diff r).analyticAt nb))
  have moves : ∀ᶠ t in 𝓝 (0 : ℂ), Sheet.Moves m (σ.comp b) (y t) t :=
    mem_of_superset nb (fun _ ht => h.moves (by simpa using ht))
  have hj : Spin m (σ.comp b) X jets := by
    refine ⟨?_, fun r => ?_⟩
    · have frozen (r) (hr : ∀ᶠ t in 𝓝 (0 : ℂ), y t r = (σ.comp b) r) :
          jets r = (C.comp (σ.comp b)) r :=
        (taylorSeries_congr hr).trans (taylorSeries_const ..)
      cases m with
      | none => exact RingHom.ext fun r => frozen r (moves.mono fun _ h => DFunLike.congr_fun h r)
      | some v =>
        refine ⟨fun c => frozen _ (moves.mono fun _ h => h.1 c), ?_⟩
        have e : (fun t => y t v.s) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (σ.comp b) v.s) + id :=
          moves.mono fun _ h => h.2
        refine (taylorSeries_congr e).trans ?_
        rw [taylorSeries_add analyticAt_const analyticAt_id, taylorSeries_const,
          taylorSeries_id, map_zero, add_zero]
        rfl
    · exact (constantCoeff_taylorSeries 0 (fun t => y t r)).trans (by rw [h.zero])
  have k := (spin_spec m b).map σ
  rw [map_X] at k
  have eq : PowerSeries.map σ (spin m b x) = taylorSeries 0 (fun t => y t x) :=
    DFunLike.congr_fun (k.unique hj) x
  have sum : HasSum (fun i => σ ((ladle (spin m b x)).coeff i) * s ^ i) (y s x) := by
    rw [← (show Function.Injective (fun n : ℕ => (n : ℤ)) from Int.ofNat_injective).hasSum_iff]
    · simp only [Function.comp_def, coeff_ladle, ← coeff_map, eq, zpow_natCast]
      simpa using hasSum_taylorSeries (diff x) (show s ∈ Metric.ball 0 a by simpa)
    · intro i hi
      have neg : i < 0 := lt_of_not_ge (fun e => hi ⟨_, Int.toNat_of_nonneg e⟩)
      have ord : (ladle (spin m b x)).HasOrder 0 := hasOrder_coe _
      rw [ord.coeff_eq_zero neg, map_zero, zero_mul]
  rw [gx_eq, RingHom.comp_apply, forward, RingHom.comp_apply, Puiseux.absolute_laurent,
    Puiseux.eval_laurent]
  exact ⟨⟨fun _ => hasOrder_coe _, sum.summable.norm⟩, sum.tsum_eq⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
