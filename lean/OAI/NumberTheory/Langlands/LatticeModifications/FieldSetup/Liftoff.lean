module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Palette
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal

/-!
# Folded itinerary of the physical trajectory

A dictionary supplement. Spell out every jump in one period.
No genericity of gauges or normalizations. Shutter commutes with
panel operations even in case of exact coincidence. Thus we can
also use the itinerary literally with collapsed event times.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Set Digit Coil

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {s : Bool} {d : S.Dial}

def Dial.lift (d : S.Dial) : Option S.clock.Aux → ℝ
  | none => Cursor.base d
  | some i => d.a₁ i

/-- Closed order conditions on *all* actual events in a period
(other than the independent shutter). -/
structure Dial.Regimented (d : S.Dial) (p : Nat.Primes) (a : S.QuakeShape) (s : Bool) :
    Prop extends Cursor.Ready (a.arr s) p d where
  stages (i) : d.t₁ i ≤ d.extra (.inl i) ∧ d.extra (.inl i) ≤ d.t₂ i ∧ d.t₂ i ≤ d.t₃ i
  encores (i) : d.a₁ i ≤ d.extra (.inr i) ∧ d.extra (.inr i) ≤ d.a₂ i

private lemma slack {t} (ht : Ordered p a s t) (i) :
    0 < S.clock.slack t (S.clock.onset i) := by
  cases i
  · exact ht.1.basic.slack_pos (by exact Nat.zero_lt_succ _) (by exact Nat.le_add_right 3 2)
  · exact ht.1.basic.aux_slack_pos ..

/-- In a strict chamber the extra jump, when present, is strictly after onset
and before the next jump. -/
lemma Ordered.encore {t} (ht : Ordered p a s t) (v i) :
    let d := S.dial t v
    d.extra i < S.clock.upper d.color (S.clock.onset i) ∧
      (d.power i ≠ 0 → d.color (S.clock.onset i) < d.extra i) := by
  dsimp only
  have upper := ((S.clock.slack_pos_iff ..).mp (slack (ht.variant v) i)).2
  rcases v with _|⟨⟨_, _⟩|⟨j, b⟩⟩
  · exact ⟨upper, fun h ↦ (h rfl).elim⟩
  · exact ⟨upper, fun h ↦ (h rfl).elim⟩
  rw [extra_eq]
  split
  · subst j
    obtain ⟨h, g, k, _⟩ := ClockData.extraTime_chain (slack ht i)
    cases b
    · exact ⟨g.trans k, fun _ ↦ h⟩
    · exact ⟨k, fun _ ↦ h.trans g⟩
  · rename_i hn
    exact ⟨upper, fun h ↦ (h (ite_eq_right hn)).elim⟩

lemma regimented (l : S.Scope p) {t} (ht : t ∈ closure {t | Ordered p a s t}) (v) :
    (S.dial t v).Regimented p a s := by
  have co j : Continuous fun t ↦ (S.dial t v).color j :=
    (continuous_apply j).comp (S.continuous_color v)
  have le {f g : S.clock.Color → ℝ} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ x, Ordered p a s x → f x ≤ g x) :
      f t ≤ g t :=
    closure_minimal (fun x => h x) (isClosed_le hf hg) ht
  have first i := le (co _) (S.continuous_extra ..) (fun _ hx => hx.extra v i)
  have next i := le (S.continuous_extra ..)
    ((S.clock.continuous_upper _).comp (S.continuous_color v)) (fun _ hx => (hx.encore v i).1.le)
  refine ⟨(sorted_closure l ht v).toReady, fun i => ⟨first _, next _, ?_⟩,
    fun i => ⟨first _, next _⟩⟩
  exact le (co _) (co _) (fun _ hx => ((hx.variant v).1.basic.mono (.inl i)
    (show 2 < (3 : Fin 5) by decide)).le)

lemma Dial.Regimented.time_mem (hd : d.Regimented p a s)
    {b} (t : S.Tooth b) :
    d.time t ∈ Icc (d.lift b) (d.lift b + logP p) := by
  cases b with
  | none =>
    obtain ⟨i, k⟩ := t
    obtain ⟨lo, hi⟩ := hd.toReady.span i
    obtain ⟨h, g, l⟩ := hd.stages i
    fin_cases k
    · exact ⟨lo.trans (h.trans g), l.trans hi⟩
    · exact ⟨lo.trans (hd.leg i), hi⟩
    · exact ⟨lo.trans h, g.trans (l.trans hi)⟩
  | some i =>
    obtain ⟨h, g⟩ := hd.encores i
    cases t
    · exact ⟨h, g.trans (hd.aux i).2⟩
    · exact hd.aux i

private lemma phase {x r u} (hr : r ∈ Icc x (x + logP p))
    (hu : u ∈ Ioc x (x + logP p)) :
    after p r u = if r < u then 0 else 1 := by
  rw [after_eq]
  obtain ⟨_, _⟩ := hr
  obtain ⟨_, _⟩ := hu
  split <;> constructor <;> push_cast <;> linarith

namespace Coil

variable (p)

-- fold shutter into (x, x+P]. turn k such that shutterFold+kP=shutter.
def turnQ (x : ℝ) := -after p x shutter

def timeQ (x : ℝ) := shutter - turnQ p x * logP p

def tagQ (x : ℝ) := ft p (turnQ p x) (beta p).z

lemma timeQ_mem (x : ℝ) : timeQ p x ∈ Ioc x (x + logP p) := by
  unfold timeQ turnQ
  rw [Int.cast_neg, neg_mul, sub_neg_eq_add]
  exact (after_eq p).mp rfl

variable {p}

/-- Both events passed. -/
def land (x : ℝ) (z : (FrameC p)ˣ) :=
  load z 0 / load (beta p).z (turnQ p x)

/-- On a period cut at x, the elementary scalar itinerary.
At r: multiply by z⁻¹; at timeQ: by tagQ.
Strict convention for event-passed. -/
def sail (x : ℝ) (z : (FrameC p)ˣ) (r u : ℝ) :=
  land x z * ((if r < u then 1 else z) /
    (if timeQ p x < u then 1 else tagQ p x))

private lemma load_phase {z : (FrameC p)ˣ} (hz : Normal z (tail z))
    {x r u} (hr : r ∈ Icc x (x + logP p)) (hu : u ∈ Ioc x (x + logP p)) (k) :
    load z (after p r u + k) = load z k * if r < u then 1 else ft p k z := by
  rw [phase hr hu, add_comm]
  split
  · rw [add_zero, mul_one]
  · rw [load_add_one hz]

lemma sail_return {z : (FrameC p)ˣ} (hz : Normal z (tail z)) (x) :
    ft p 1 (land x z) = land x z * (z / tagQ p x) := by
  unfold land tagQ
  have h := load_add_one hz 0
  rw [ft_zero, add_comm] at h
  rw [map_div, ← mul_div_mul_comm, ← load_add_one (normal_tag _), ← h,
    add_comm (turnQ p x), load_turn, load_turn, mul_div_mul_left_eq_div]

lemma single_sail {z : (FrameC p)ˣ} (hz : Normal z (tail z))
    {x r u} (hr : r ∈ Icc x (x + logP p)) (hu : u ∈ Ioc x (x + logP p)) :
    single z r u = sail x z r u := by
  have h := load_phase hz hr hu 0
  rw [add_zero, ft_zero] at h
  have k := load_phase (normal_tag (beta p)) (Ioc_subset_Icc_self (timeQ_mem p x)) hu (turnQ p x)
  rw [← after_turn, show timeQ p x + _ = shutter from sub_add_cancel ..] at k
  rw [single, h, k, mul_div_mul_comm]
  rfl

end Coil


/-- At the vertex indexed by exactly those legs whose events have occurred. -/
def Cursor.Reached (a : S.QuakeShape) (s : Bool) (t : S.Leg → ℝ) (u : ℝ)
    (j : (a.profile s).Vertex) : Prop :=
  ∀ i : (a.profile s).Leg, i.val < j.val ↔ t ((a.arr s).legEquiv i) < u

namespace Scope.Plate

open Matrix MGL

/-- Scalar in the period. -/
def ship (X : l.Plate a s) (d : S.Dial) (b : Option S.clock.Aux) (u : ℝ) :=
  ∏ t : S.Tooth b, sail (d.lift b) (X.z t.panel) (d.time t) u ^ d.mult t

variable {X : l.Plate a s}

lemma Realized.normal_tag (hx : X.Realized) (i) :
    Normal (X.z i) (tail (X.z i)) := by
  obtain ⟨w, y, h⟩ := hx
  rw [h.z]
  exact Coil.normal_tag _

private lemma sail_amplitude (hx : X.Realized) (hd : d.Regimented p a s)
    {b u} (hu : u ∈ Ioc (d.lift b) (d.lift b + logP p)) :
    amplitude d X.z b u = X.ship d b u := by
  rw [amplitude_eq, ship]
  refine Finset.prod_congr rfl (fun t _ ↦ ?_)
  rw [single_sail (hx.normal_tag t.panel) (hd.time_mem t) hu]

private lemma reached {t u k j} (h : Cursor.At (a.arr s) p t u k j)
    (hk : k = 0) : Cursor.Reached a s t u j := by
  subst k
  intro i
  have := after_le p (r := t ((a.arr s).legEquiv i)) (u := u) (k := 0)
  rw [h i, Int.cast_zero, zero_mul, add_zero] at this
  exact Iff.trans (by split <;> omega) this

/-- Main itinerary. Exact framing on this half-open period.
For recut j, u here is time+j; extend by path_turn. -/
lemma main_itinerary (hx : X.Realized) (hd : d.Regimented p a s)
    {u} (hu : u ∈ Ioc (d.lift none) (d.lift none + logP p)) :
    ∃ i j, Cursor.Reached a s (d.std a.step) u i ∧ Cursor.Reached a s (d.dual a.step) u j ∧
      (X.traj d none).M u =
        Fr.rat X.mainRat * GeneralLinearGroup.scalar _ (X.ship d none u) *
          l.combine (X.vertex i, X.vertex j) := by
  have e : (Cursor.main (a.arr s) p d u).1 = 0 := by
    apply (after_eq p).mpr
    rwa [Int.cast_zero, zero_mul, add_zero]
  have h := hd.toReady.read u
  refine ⟨_, _, reached h.std e, reached h.dual e, ?_⟩
  change X.mainM d u = _
  rw [mainM, mainAt, e, twist_zero, ← sail_amplitude hx hd hu]
  rfl

/-- Auxiliary itinerary. The period begins at a₁. -/
lemma aux_itinerary (hx : X.Realized) (hd : d.Regimented p a s) {i u}
    (hu : u ∈ Ioc (d.a₁ i) (d.a₁ i + logP p)) :
    (X.traj d (some i)).M u =
      GeneralLinearGroup.scalar _ (X.ship d (some i) u) *
        if d.a₂ i < u then 1 else contragredient (X.aux i) := by
  have e : after p (d.a₁ i) u = 0 := (after_eq p).mpr (by simpa)
  rw [← sail_amplitude hx hd hu]
  change X.auxM d i u = _
  rw [auxM, auxAt, Cursor.aux, e, phase (hd.aux i) hu]
  simp only [twist_zero, decide_eq_true_eq, amplitude]
  split <;> simp

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
