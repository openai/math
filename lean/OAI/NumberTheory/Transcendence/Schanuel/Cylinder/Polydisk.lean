module

public import OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Disc
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ChangeOfLabels
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Polydisk estimate

Starting from the cylinder rule. In several cylindrical variables:
axis-parallel interpolation → disk interpolation. First quantitatively,
before Growth (`Rule.polydisk`): changing the circle sample one coordinate
at a time and applying the rule, comparing centers.

We then use this estimate to obtain the result we need,
`Tubular.disc` for a field in a small-volume batch. Here we do
macro → arenas → cylinder rule → macro. The field needs some internal
representation (an actual sequence of families on which to apply
the rule; we assume continuity for convenience). Uniform estimates
on such representatives follow from the macro exact hypotheses
by considering sequences of any inputs in range and passing
from macro identities to small distances in units √(log k).
In the other direction, when returning to the macro level,
small distances will imply macro identities since we are at small volume.
This file uses `SmallStage` to abstract what we need; in our application,
the volume bound comes from taking a finite-width digit cut.
-/

public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder

open CAT Circuit Metric
open scoped Real

variable {A : StateSpace} {X J : Type}

@[expose] section
variable [AddCommGroup X]

/-- Continuous-field version of barrel data, on the normalized cylinder
where the period is `1/P`. -/
structure Column (d L P : ℝ) (g : Equiv.Perm X) (f : ℂ → A X) : Prop where
  caps : ∀ w, StateSpace.Caps 0 1 (f w)
  cont : Continuous f
  shift (w w' : ℂ) (n : ℤ) (hw : ‖w‖ ≤ L) (hw' : ‖w'‖ ≤ L)
      (hs : ‖w - w' - n / P‖ ≤ Real.exp (-P)) :
      dist (f w) (run (g ^ n) (f w')) ≤ d
  vertical (u : ℂ → ℂ) (hu : Sail L u)
      (x : C(Circle, A X)) (hx : ∀ z : Circle, x z = f (u z)) :
      dist (wCenter x) (f (u 0)) ≤ d

end

section
variable {L : ℝ} {u : ℂ → ℂ}

private theorem Sail.const {c : ℂ} (h : ‖c‖ ≤ L) : Sail L (fun _ => c) :=
  ⟨analyticOnNhd_const, fun _ _ => h⟩

private theorem Sail.zero_bound (hu : Sail L u) : ‖u 0‖ ≤ L :=
  hu.bound _ (mem_closedBall_self zero_le_one)

private theorem Sail.circle (hu : Sail L u) :
    Continuous (fun z : Circle => u z) :=
  hu.analytic.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)

private theorem Sail.scale (hu : Sail L u) (a : ℂ) :
    Sail (L * ‖a‖) (fun z => u z * a) where
  analytic := hu.analytic.mul analyticOnNhd_const
  bound z hz := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hu.bound z hz) (norm_nonneg _)

end

private def factor (P : ℝ) : ℂ :=
  P * (2 * Real.pi * Complex.I)

private theorem factor_bound {P : ℝ} (hp : 1 ≤ P) :
    P ≤ ‖factor P‖ := by
  have h : 0 ≤ P := zero_le_one.trans hp
  simp only [factor, norm_mul, Complex.norm_real, Real.norm_of_nonneg h,
    Complex.norm_I, mul_one, Complex.norm_ofNat,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact le_mul_of_one_le_right h (by linarith [Real.two_le_pi])

private theorem column_to_barrel [AddCommGroup X]
    {d P H L : ℝ} {g : Equiv.Perm X} {f : ℂ → A X}
    (hc : Column d L P g f) (hd : 0 ≤ d) (hp : 1 ≤ P) (hh : P ≤ H) :
    Cylindrical d (L * ‖factor P‖) H g (fun w => f (w * (factor P)⁻¹)) := by
  let a := factor P
  have ha : 1 ≤ ‖a‖ := hp.trans (factor_bound hp)
  have ha0 : ‖a‖ ≠ 0 := (zero_lt_one.trans_le ha).ne'
  have bound {w : ℂ} (hw : ‖w‖ ≤ L * ‖a‖) :
      ‖w * a⁻¹‖ ≤ L := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_le_iff₀ (zero_lt_one.trans_le ha)).mpr hw
  refine ⟨fun _ => hc.caps _, ?_, ?_⟩
  · intro w w' n hw hw' hs
    apply hc.shift _ _ n (bound hw) (bound hw')
    have e :
        w * a⁻¹ - w' * a⁻¹ - n / P =
        (w - w' - n * (2 * Real.pi * Complex.I)) * a⁻¹ := by
      have hp0 : (P : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans_le hp).ne'
      rw [sub_mul, sub_mul]
      congr 1
      apply (mul_left_inj' (norm_ne_zero_iff.mp ha0)).mp
      rw [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp ha0)]
      unfold a factor
      rw [← mul_assoc, div_mul_cancel₀ _ hp0, mul_one]
    rw [e, norm_mul, norm_inv]
    calc
      _ ≤ Real.exp (-H) * ‖a‖⁻¹ :=
        mul_le_mul_of_nonneg_right hs (inv_nonneg_of_nonneg (norm_nonneg _))
      _ ≤ Real.exp (-H) :=
        mul_le_of_le_one_right (Real.exp_pos _).le (inv_le_one_of_one_le₀ ha)
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hh)
  · intro u hu
    have hu' := hu.scale a⁻¹
    rw [norm_inv, mul_inv_cancel_right₀ ha0] at hu'
    let x : C(Circle, A X) := ⟨_, hc.cont.comp hu'.circle⟩
    refine ⟨x, ⟨fun _ => hc.caps _, ?_⟩, hc.vertical _ hu' x (fun _ => rfl)⟩
    intro z
    exact (dist_self _).trans_le hd

private theorem telescope [DecidableEq J] {Y : Type*} [PseudoMetricSpace Y]
    {φ : Finset J → Y} {d : ℝ}
    (h : ∀ (s : Finset J) (j : J), j ∉ s → dist (φ (insert j s)) (φ s) ≤ d)
    (s : Finset J) :
    dist (φ s) (φ ∅) ≤ s.card * d := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), add_mul, one_mul]
    exact (dist_triangle _ _ _).trans (add_le_add (h s j hj) ih)

/-- Axis columns imply disk comparison. Compare analytic disks in several
variables, with each coordinate of `u` analytic and bounded. -/
theorem Rule.polydisk {p : StateSpace → ℝ → Prop} (rule : Rule p)
    (J : Type) [Fintype J] [DecidableEq J] {C : ℝ} (hc : 0 < C)
    {L : ℝ} (hl : 1 ≤ L) {ε : ℝ} (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ R : ℝ, L ≤ R ∧ ∃ P₀ : ℝ,
    ∀ (A : StateSpace) (k : ℝ), 2 ≤ k → p A k →
    ∀ (X : Type) [AddCommGroup X] [Alphabet X], width X ≤ C * Real.log k →
    ∀ P : ℝ, P₀ ≤ P →
    ∀ F : (J → ℂ) → A X, Continuous F →
    (∀ j : J, ∃ g, ∀ v : J → ℂ, (∀ j', ‖v j'‖ ≤ R) →
      Column (τ * √(Real.log k)) R P g (fun w => F (Function.update v j w))) →
    ∀ u : ℂ → J → ℂ, (∀ j, Sail L (fun z => u z j)) →
    ∀ x : C(Circle, A X), (∀ z : Circle, x z = F (u z)) →
    dist (wCenter x) (F (u 0)) ≤ ε * √(Real.log k) := by
  let η := ε / (Fintype.card J + 1)
  have hη : 0 < η := div_pos he (by positivity)
  obtain ⟨τ, hτ, M, hm, H₀, h⟩ := rule C hc η hη
  let R := M * (2 * L)
  have h2 : 1 ≤ 2 * L := by linarith
  have hr : L ≤ R := (show L ≤ 2 * L by linarith).trans
    (le_mul_of_one_le_left (zero_le_one.trans h2) hm)
  refine ⟨τ, hτ, R, hr, max 1 H₀, ?_⟩
  intro A k hk hp X _ _ hx P hP F hF columns u hu x hh
  let a := factor P
  let H := 2 * L * ‖a‖
  obtain ⟨hp₁, hp₂⟩ := max_le_iff.mp hP
  have hpa : P ≤ ‖a‖ := factor_bound hp₁
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hp₁.trans hpa)).ne'
  have hpH : P ≤ H := hpa.trans (le_mul_of_one_le_left (norm_nonneg _) h2)
  specialize h H (hp₂.trans hpH) A k hk hp X hx

  -- Circle samples with only axes in s varying.
  let v (s : Finset J) (z : Circle) (j : J) :=
    if j ∈ s then u z j else u 0 j
  let y (s : Finset J) : C(Circle, A X) :=
    ⟨fun z => F (v s z), hF.comp (continuous_pi fun j => by
      by_cases hj : j ∈ s
      · simpa only [v, ite_eq_left hj] using (hu j).circle
      · simp only [v, ite_eq_right hj]
        exact continuous_const)⟩
  have xe : x = y Finset.univ := ContinuousMap.ext fun z =>
    (hh z).trans (congrArg F (funext fun j => (ite_eq_left (Finset.mem_univ j)).symm))
  have ye : y ∅ = ContinuousMap.const _ (F (u 0)) :=
    ContinuousMap.ext fun _ => congrArg F (funext fun j => ite_eq_right (Finset.notMem_empty j))
  rw [xe, ← wCenter_const (F (u 0)), ← ye]
  refine (telescope (φ := fun s => wCenter (y s)) (d := η * √(Real.log k)) ?_ _).trans ?_
  case refine_2 =>
    rw [Finset.card_univ, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [show η = ε / (Fintype.card J + 1) from rfl, ← mul_div_assoc,
      div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le

  -- One cylinder estimate, with other coordinates held on their circle samples.
  intro s j hj
  obtain ⟨g, hg⟩ := columns j
  let f z w := F (Function.update (v s z) j (w * a⁻¹))
  have hd : 0 ≤ τ * √(Real.log k) := by positivity
  have hf (z) : Cylindrical (τ * √(Real.log k)) (M * H) H g (f z) := by
    rw [show M * H = R * ‖a‖ by unfold R H; ring]
    refine column_to_barrel (hg _ ?_) hd hp₁ hpH
    intro i
    unfold v
    split
    · exact ((hu i).bound _ (sphere_subset_closedBall z.property)).trans hr
    · exact (hu i).zero_bound.trans hr
  specialize h g f hf
  rw [show H / 2 = L * ‖a‖ by unfold H; ring] at h
  have model (u' : ℂ → ℂ) (t : Finset J)
      (e : ∀ z : Circle, Function.update (v s z) j (u' z) = v t z) :
      Models (τ * √(Real.log k)) (fun z => f z (u' z * a)) (y t) :=
    have e' (z : Circle) : f z (u' z * a) = y t z := by
      unfold f
      rw [mul_inv_cancel_right₀ ha, e]
      rfl
    ⟨fun z => e' z ▸ (hf z).caps _, fun z => by rw [e', dist_self]; exact hd⟩
  have hz := (hu j).scale a
  apply h _ _ hz (Sail.const hz.zero_bound) rfl
  · exact model (fun z => u z j) _ fun _ => funext fun i => by
      by_cases hi : i = j <;> simp [v, hi]
  · exact model (fun _ => u 0 j) _ fun _ => funext fun i => by
      by_cases hi : i = j <;> simp [v, hi, hj]

/-! ## From centers to disks -/

open Growth Filter
open scoped Alphabet

section Recenter
variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts] {X : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

omit [StateSpace.Facts] in
private theorem inner_at (z : ClosedUnitDisc) :
    ∃ v : ℂ → ℂ, AnalyticOnNhd ℂ v (closedBall 0 1) ∧
      Set.MapsTo v (closedBall 0 1) (closedBall 0 1) ∧
      Set.MapsTo v (sphere 0 1) (sphere 0 1) ∧ v 0 = z := by
  rcases disk_cases z.property with h | ⟨w, h⟩
  · exact ⟨_, discMove.analytic h, discMove.maps_closedBall h,
      discMove.maps_sphere h, discMove.at_zero _⟩
  · exact ⟨fun _ => z, analyticOnNhd_const, fun _ _ => z.property,
      fun _ _ => h.symm ▸ w.property, rfl⟩

/-- Test interpolation at center also after holomorphic reparametrizations. -/
theorem disc_of_center {x : (ι → ClosedUnitDisc) → LimitState B X} (hc : HasContinuousRep x)
    (test : ∀ (v : ι → ℂ → ℂ), (∀ i, AnalyticOnNhd ℂ (v i) (closedBall 0 1)) →
      ∀ h : ∀ i, Set.MapsTo (v i) (closedBall 0 1) (closedBall 0 1),
        let y := fun z : ι → ClosedUnitDisc => x (fun i => ⟨v i (z i), h i (z i).property⟩)
        discExtension y 0 = y 0) : Disc x := by
  refine hc.disc_discExtension.congr fun z => ?_
  choose v hv h hs hv0 using fun i => inner_at (z i)
  let V (w : ι → ClosedUnitDisc) : ι → ClosedUnitDisc := fun i => ⟨v i (w i), h i (w i).property⟩
  have hV : V 0 = z := funext fun i => Subtype.ext (hv0 i)
  have d : Disc (discExtension x ∘ V) :=
    hc.disc_discExtension.comp (fun i => (hv i).continuousOn)
      (fun i => (hv i).differentiableOn.mono ball_subset_closedBall) h
  rw [← hV]
  refine Eq.trans ?_ (test v hv h)
  exact d.eq_extendBoundary (loop := fun ζ => x (V (rim ζ)))
    (fun ζ => hc.discExtension_rim (fun i => ⟨_, hs i (ζ i).property⟩)) 0

end Recenter

/-! ## Macroscopic tube principle -/

section Tube
variable {ι : Type} [StateSpace.Facts]

@[expose] section

/-- Conditions packaging finite-volume compatibility of object equality and
distance at signal scale. -/
structure SmallStage (B : ScaledFamily ι) (X : ι → Type) [∀ i, AddCommGroup (X i)]
    [∀ i, Alphabet (X i)] (k : ι → ℝ) : Prop where
  sturdy : Sturdy B k
  size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in B.U,
    2 ≤ k i ∧ width (X i) ≤ C * Real.log (k i)
  equal {f g : StateFamily B X} {x y : LimitState B X} (hf : f.Represents x) (hg : g.Represents y) :
    x = y ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in B.U,
      dist (f i) (g i) ≤ ε * √(Real.log (k i))

end

variable [DecidableEq J] {B : ScaledFamily ι} {X : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

@[expose] section

/-- Input to the tube principle. Cylinder frequency `P`. -/
structure Tubular (P : ι → ℝ) (F : (ι → J → ℂ) → LimitState B X) : Prop where
  grows : Tendsto P B.U atTop
  present : ∃ f : ∀ i, (J → ℂ) → B.arena i (X i),
    (∀ i, Continuous (f i)) ∧ (∀ i v, StateSpace.Caps 0 1 (f i v)) ∧
    ∀ (v : ι → J → ℂ) (R : ℝ), (∀ i j, ‖v i j‖ ≤ R) →
      StateFamily.Represents (fun i => f i (v i)) (F v)
  vertical (j : J) (v : ι → J → ℂ) (R : ℝ) (hv : ∀ i j, ‖v i j‖ ≤ R)
      (u : ι → ℂ → ℂ) (hu : ∀ i, Sail R (u i)) :
    Disc (fun z => F (fun i => Function.update (v i) j (u i (z i))))
  shift (j : J) : ∃ g : ∀ i, Equiv.Perm (X i),
    ∀ (v : ι → J → ℂ) (R : ℝ), (∀ i j, ‖v i j‖ ≤ R) →
    ∀ (w w' : ι → ℂ) (n : ι → ℤ),
      (∀ i, ‖w i‖ ≤ R) → (∀ i, ‖w' i‖ ≤ R) →
      (∀ i, ‖w i - w' i - n i / P i‖ ≤ Real.exp (-P i)) →
      ∃ e : ∀ i, X i ≃+ X i,
        (∀ i, (e i).toEquiv = (g i) ^ n i) ∧
        F (fun i => Function.update (v i) j (w i)) =
          LimitState.relabel (fun i => (e i).toEquiv)
            (F (fun i => Function.update (v i) j (w' i)))

end

omit [StateSpace.Facts] in
private theorem uniform {l : Filter ι} {Y : ι → Type*} {a b : ∀ i, Y i → Prop}
    (hn : ∀ i, ∃ y, a i y)
    (h : ∀ y : ∀ i, Y i, (∀ i, a i (y i)) → ∀ᶠ i in l, b i (y i)) :
    ∀ᶠ i in l, ∀ y, a i y → b i y := by
  have step (i) : ∃ y, a i y ∧ (b i y → ∀ z, a i z → b i z) := by
    by_cases s : ∀ z, a i z → b i z
    · exact (hn i).imp fun _ ha => ⟨ha, fun _ => s⟩
    · push Not at s
      exact s.imp fun _ ⟨ha, hb⟩ => ⟨ha, fun h => (hb h).elim⟩
  choose y hy he using step
  exact (h y hy).mono he

variable {k P : ι → ℝ} {F : (ι → J → ℂ) → LimitState B X}

private theorem columns (stage : SmallStage B X k) (tube : Tubular P F)
    (f : ∀ i, (J → ℂ) → B.arena i (X i))
    (fc : ∀ i, Continuous (f i)) (fa : ∀ i v, StateSpace.Caps 0 1 (f i v))
    (fs : ∀ (v : ι → J → ℂ) (R : ℝ), (∀ i j, ‖v i j‖ ≤ R) →
      StateFamily.Represents (fun i => f i (v i)) (F v))
    {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ) (j : J) :
    ∀ᶠ i in B.U, ∃ g, ∀ v : J → ℂ, (∀ j', ‖v j'‖ ≤ R) →
      Column (τ * √(Real.log (k i))) R (P i) g
        (fun w => f i (Function.update v j w)) := by
  obtain ⟨g, hg⟩ := tube.shift j
  let d i := τ * √(Real.log (k i))
  suffices hh : ∀ᶠ i in B.U, ∀ v : J → ℂ, (∀ j', ‖v j'‖ ≤ R) →
      Column (d i) R (P i) (g i) (fun w => f i (Function.update v j w)) from
    hh.mono fun i hi => ⟨_, hi⟩
  refine uniform (fun _ => ⟨fun _ => 0, fun _ => (norm_zero.trans_le hR)⟩) ?_
  intro v hv
  let G i w := f i (Function.update (v i) j w)
  have gc i : Continuous (G i) :=
    (fc i).comp ((continuous_update (A := fun _ => ℂ) j).comp
      ((continuous_const (y := v i)).prodMk continuous_id))
  have represents (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ R) :
      StateFamily.Represents (fun i => G i (w i)) (F (fun i => Function.update (v i) j (w i))) := by
    apply fs _ R
    intro i j'
    by_cases h : j' = j
    · simpa [h] using hw i
    · simpa [h] using hv i j'

  have shift : ∀ᶠ i in B.U, ∀ t : ℂ × ℂ × ℤ,
      ‖t.1‖ ≤ R ∧ ‖t.2.1‖ ≤ R ∧
        ‖t.1 - t.2.1 - t.2.2 / P i‖ ≤ Real.exp (-P i) →
      dist (G i t.1) (run ((g i) ^ t.2.2) (G i t.2.1)) ≤ d i := by
    refine uniform (fun _ => ⟨(0, 0, 0), by simp [hR, Real.exp_nonneg]⟩) ?_
    intro t ht
    obtain ⟨e, he, heq⟩ := hg v R hv _ _ _ (fun i => (ht i).1)
      (fun i => (ht i).2.1) (fun i => (ht i).2.2)
    have close := (stage.equal (represents _ (fun i => (ht i).1))
      ((represents _ (fun i => (ht i).2.1)).run e)).mp heq τ hτ
    filter_upwards [close] with i hi
    rw [← he i]
    exact hi

  have vert : ∀ᶠ i in B.U,
      ∀ u : ℂ → ℂ, Sail R u →
        ∀ x : C(Circle, B.arena i (X i)), (∀ z, x z = G i (u z)) →
          dist (wCenter x) (G i (u 0)) ≤ d i := by
    refine uniform (fun _ => ⟨_, Sail.const (norm_zero.trans_le hR)⟩) ?_
    intro u hu
    refine uniform (fun i => ⟨⟨_, (gc i).comp (hu i).circle⟩, fun _ => rfl⟩) ?_
    intro x hx
    let D := fun z : ι → ClosedUnitDisc => F (fun i => Function.update (v i) j (u i (z i)))
    have hd : Disc D := tube.vertical j v R hv u hu
    have h1 : StateFamily.Represents (fun i => wCenter (x i)) (discExtension D 0) := by
      apply StateFamily.represents_extendBoundary_zero
      · intro i z; rw [hx]; exact fa i _
      · intro ζ
        simp only [hx]
        exact represents _ (fun i => (hu i).bound _ ((rim ζ i).property))
    have h2 : StateFamily.Represents (fun i => G i (u i 0)) (D 0) :=
      represents _ (fun i => (hu i).zero_bound)
    exact (stage.equal h1 h2).mp (hd.discExtension_eq 0) τ hτ
  filter_upwards [shift, vert] with i si vi
  exact ⟨fun _ => fa i _, gc i, fun w w' n h h' hs => si (w, w', n) ⟨h, h', hs⟩, vi⟩

private theorem center [Fintype J] (stage : SmallStage B X k)
    (tube : Tubular P F) {L : ℝ} (hL : 1 ≤ L)
    (u : ι → ℂ → J → ℂ) (hu : ∀ i j, Sail L (fun z => u i z j)) :
    discExtension (fun z => F (fun i => u i (z i))) 0 = F (fun i => u i 0) := by
  obtain ⟨f, fc, fa, fs⟩ := tube.present
  let x (i) : C(Circle, B.arena i (X i)) :=
    ⟨fun z => f i (u i z), (fc i).comp (continuous_pi fun j => (hu i j).circle)⟩
  have h1 : StateFamily.Represents (fun i => wCenter (x i)) (discExtension (fun z => F (fun i => u i (z i))) 0) :=
    StateFamily.represents_extendBoundary_zero _ (fun i _ => fa i _) fun ζ =>
      fs _ L (fun i j => (hu i j).bound _ ((rim ζ i).property))
  apply (stage.equal h1 (fs _ L (fun i j => (hu i j).zero_bound))).mpr
  intro ε he
  obtain ⟨p, rule, hp⟩ := stage.sturdy
  obtain ⟨C, hc, hb⟩ := stage.size
  obtain ⟨τ, hτ, R, hR, P₀, test⟩ := rule.polydisk J hc hL he
  have ax := eventually_all.mpr
    (columns stage tube f fc fa fs (zero_le_one.trans (hL.trans hR)) hτ)
  filter_upwards [hb, tube.grows.eventually (eventually_ge_atTop P₀), ax]
    with i hi hl hh
  exact test _ _ hi.1 (hp i) _ hi.2 _ hl _ (fc i) hh _ (hu i) _ (fun _ => rfl)

/-- **Tube principle:** for a cylindrical field in a small-volume batch,
axis disk interpolation implies general disk interpolation. -/
theorem Tubular.disc [Finite J] (tube : Tubular P F)
    (stage : SmallStage B X k) {L : ℝ}
    (u : ι → ℂ → J → ℂ) (hu : ∀ i j, Sail L (fun z => u i z j)) :
    Disc (fun z => F (fun i => u i (z i))) := by
  let := Fintype.ofFinite J
  apply disc_of_center
  · obtain ⟨f, fc, fa, fs⟩ := tube.present
    exact ⟨fun i z => f i (u i z),
      fun i => (fc i).comp (continuous_pi fun j =>
        continuousOn_iff_continuous_domRestrict.mp (hu i j).analytic.continuousOn),
      fun i _ => fa i _, fun z => fs _ L (fun i j => (hu i j).bound _ (z i).property)⟩
  · intro v hv h
    exact center stage tube (le_max_left 1 L) (fun i z => u i (v i z)) fun i j =>
      ⟨(hu i j).analytic.comp (hv i) (h i), fun z hz =>
        ((hu i j).bound _ (h i hz)).trans (le_max_right _ _)⟩

end Tube

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder
