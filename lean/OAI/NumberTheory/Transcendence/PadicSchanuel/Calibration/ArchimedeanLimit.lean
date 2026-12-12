module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.SpecializationData

/-!
# Limits of archimedean torus specializations

One chooses limiting values of the specialization coordinates along the
ultrafilter and preserves the required endpoint inequalities.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter OAI.NumberTheory.Transcendence.Schanuel Places ThermalPrice
open scoped Topology

section
variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}

private def coordinateValues (A : Preset B) (i : I) : Set ℂ :=
  Set.range (A.raw i) ∪ Set.range (fun x : Coord n × ℕ => (B.X i x.1).coeff x.2)

private lemma coordinateValues_countable (A : Preset B) (i : I) : (coordinateValues A i).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

variable {A : Preset B} {i : I}
variable {sig : ℕ → Arch} {σ : Arch}
variable (dr : ∀ x ∈ coordinateValues A i, Tendsto (fun k => sig k x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (σ x)))
include dr

private lemma tendsto_log (x) (hx : x ∈ coordinateValues A i) :
    Tendsto (fun k => (Place.arch (sig k)).log x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 ((Place.arch σ).log x)) := by
  by_cases e : x = 0
  · simp [e, Place.log]
  exact (dr x hx).norm.log (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr e))

private lemma tendsto_on_adjoin (x) (hx : x ∈ Algebra.adjoin ℤ (Set.range (P.b i))) :
    Tendsto (fun k => sig k x) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (σ x)) := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨j, rfl⟩ := h
    exact dr _ (Or.inl ⟨.x j,rfl⟩)
  | algebraMap r =>
    simp
  | add x y _ _ hx hy =>
    simpa only [map_add] using hx.add hy
  | mul x y _ _ hx hy =>
    simpa only [map_mul] using hx.mul hy

private lemma heightBounds_of_tendsto {N r b}
    (h : ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, Envelope A i N (.arch (sig k)) r b) :
    Envelope A i N (.arch σ) r b := by
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨hk.nonneg, hk.le, hk.a, ?_, ?_, ?_, ?_⟩
  · have val (τ : Arch) : (Place.arch τ).log N = Real.log ‖(N : ℂ)‖ := by
      change Real.log ‖τ N‖ = _
      rw [map_natCast]
    rw [val, ← val (sig k)]
    exact hk.logN
  · exact fun j d =>
      le_of_tendsto (tendsto_log dr _ (Or.inr ⟨⟨j, d⟩, rfl⟩)) (h.mono fun _ h => h.coeff j d)
  · exact fun q =>
      le_of_tendsto (tendsto_log dr _ (Or.inl ⟨q, rfl⟩)) (h.mono fun _ h => h.upper q)
  · exact fun q =>
      le_of_tendsto (tendsto_log dr _ (Or.inl ⟨q, rfl⟩)).neg (h.mono fun _ h => h.lower q)

variable {N : ℕ} {u y : ℕ → ℂ}

private lemma tendsto_center {u₀ y₀ : ℂ}
    (hu : Tendsto u OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 u₀)) (hy : Tendsto y OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 y₀)) (arc q) :
    Tendsto (fun k => A.center i N (.arch (sig k) (u k) (y k)) arc q) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
      (𝓝 (A.center i N (.arch σ u₀ y₀) arc q)) := by
  cases q with
  | x j =>
    cases arc
    · exact dr _ (Or.inl ⟨.x j, rfl⟩)
    simp only [Preset.center, ↓reduceIte, Base.rise, add_sub_cancel,
      Polynomial.eval₂_eq_sum_range]
    apply tendsto_finsetSum
    intro d _
    exact (dr _ (Or.inr ⟨⟨j, d⟩, rfl⟩)).mul ((hy.pow _).pow _)
  | t =>
    cases arc
    · exact dr _ (Or.inl ⟨.t,rfl⟩)
    exact hy.pow _
  | u => exact hu.pow _
  | _ =>
    rw [Preset.center]
    exact dr _ (Or.inl ⟨_, rfl⟩)

omit dr in
private lemma exists_limit_mem_sphere {r : ℝ} {w : ℕ → ℂ} (h : ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, ‖w k‖ = r) :
    ∃ w₀ : ℂ, ‖w₀‖ = r ∧ Tendsto w OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 w₀) := by
  obtain ⟨w₀, hw, lim⟩ := (isCompact_sphere (0:ℂ) r).ultrafilter_le_nhds'
    (OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud.map w) (h.mono fun _ e => by rwa [Metric.mem_sphere, dist_zero_right])
  exact ⟨w₀, by simpa using hw, lim⟩

private lemma still [NeZero N] {s : ℝ} (M : Marks A i N)
    (h : ∀ᶠ k in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, Ready A i N (.arch (sig k) (u k) (y k)) s) :
    ∃ p : ℂ × ℂ,
      (A.torusCenters i σ p.1 p.2).RegularSplit (C.k i) C.a s ∧
      ‖p.2‖ = Real.exp (Real.log ‖t‖ * C.k i ^ C.a) ∧
      (∀ arc q, Tendsto (fun k => A.center i N (.arch (sig k) (u k) (y k)) arc q) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
        (𝓝 ((A.torusCenters i σ p.1 p.2).q arc false false q))) ∧
      ∀ j, (A.torusCenters i σ p.1 p.2).q true false false (.x j) ∈ Complex.slitPlane := by
  let H := (Shot.arch σ 0 0).h (C.k i) C.a
  obtain ⟨u₀, un, hu⟩ := exists_limit_mem_sphere (w := u) (r := Real.exp (-(C.k i ^ s) / N / H))
    (h.mono fun _ hk => hk.radius_u)
  obtain ⟨y₀, yn, hy⟩ := exists_limit_mem_sphere (w := y) (r := Real.exp (Real.log ‖t‖ * C.k i ^ C.a / N / H))
    (h.mono fun _ hk => hk.radius_y)
  have ready : Ready A i N (.arch σ u₀ y₀) s := by
    obtain ⟨k, hk⟩ := h.exists
    exact ⟨hk.margin, hk.tame, heightBounds_of_tendsto dr (h.mono fun _ h => h.envelope), un, yn⟩
  refine ⟨⟨u₀ ^ N, y₀ ^ N⟩, ready.exists_regularSplit rfl (A.torusCenters_q_eq_center i N σ u₀ y₀), ?_, fun arc q => ?_, fun j => ?_⟩
  · have av : (Shot.arch σ u₀ y₀).v.a = 1 := rfl
    have yr := ready.y_pow
    rw [Shot.h, av, ite_eq_right one_ne_zero, div_one] at yr
    exact yr
  · dsimp only
    rw [Preset.torusCenters_q_eq_center]
    exact tendsto_center dr hu hy arc q
  · dsimp only
    rw [Preset.torusCenters_q_eq_center]
    exact Complex.mem_slitPlane_of_norm_lt_one (ready.branch M j).small

end

variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

private lemma b_sub (b : MarkedCover A s u) {σ} (dr : ComplexPoints.ConvergesAtEmbeddings s.f () (coordinateValues A) σ) (j) :
    s.clock.Sub (fun i => Real.log ‖σ i (P.b (s.f.n i) j)‖) := by
  intro ε hε
  have fee := ((D.clock.kpow_rate (ε/2)).mul_sub
    ((D.clock.sub_const 1).add (P.b_height j))).le (half_lt_self hε)
  filter_upwards [s.f.eventually fee,
    b.easy.nominal dr (fun m => P.b m j) (.of_forall fun _ => Or.inl ⟨.x j,rfl⟩)
      _ (half_pos hε)] with i hf hi
  exact hi.trans hf

public lemma MarkedCover.portrait [Fact L.Prime] (b : MarkedCover A s u) :
    ∃ F : Sprite A s, ∀ᶠ i in s.f.V,
      (∀ arc q, Tendsto
        (fun k => A.center (s.f.n i) (s.rootsOfUnityOrder L (s.f.n i)) (b.screen.shot i k) arc q)
        OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 ((F.torusCenters i).q arc false false q))) ∧
      ∀ j, (F.torusCenters i).q true false false (.x j) ∈ Complex.slitPlane := by
  obtain ⟨σ, dr⟩ := b.easy.limit () (coordinateValues A) (coordinateValues_countable A)
  obtain ⟨z, hz⟩ := ((dr.and b.arch).mono fun i hi =>
    still (u := fun k => (b.screen.shot i k).u) (y := fun k => (b.screen.shot i k).y)
      hi.1 (b.mark _) hi.2).choice
  let F : Sprite A s := {
    σ := σ
    u := fun i => (z i).1
    y := fun i => (z i).2
    easy := b.easy
    drifts := dr.mono fun _ h => tendsto_on_adjoin h
    b_sub := b_sub b dr
    exists_regularSplit := hz.mono fun _ h => h.1
    y_norm := hz.mono fun _ h => h.2.1 }
  exact ⟨F, hz.mono fun _ h => h.2.2⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
