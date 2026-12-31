module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Camera
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
Coupling the episode with the Camera at the annual and limit venues.

Equality of tags across the slots also holds at the venue limit,
by bracket separation. Thus the spire there witnesses the required
station geometry. The episode width vector agrees with that of
the ungated dab.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hint

open Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
  {U : UFrame I}

lemma same_limit {v : I → Venue l y} {v₀ : Venue l y} {Z : Finset ℕ}
    (lim : Venue.Limit U Z v v₀) {x z} (hx : x ∈ Z) (hz : z ∈ Z)
    (same : ∀ᶠ i in U.f, (v i).tag x = (v i).tag z) :
    v₀.tag x = v₀.tag z := by
  have pl : 0 < Real.log p := Real.log_pos (by exact_mod_cast p.property.one_lt)
  funext k
  apply Tag.ext
  apply sub_eq_zero.mp
  apply Witt.bracket_sep
  intro s
  let d := s * Real.log p
  obtain ⟨i, e, lx, lz⟩ := (same.and ((lim x hx k d).and (lim z hz k d))).exists
  rw [e] at lx
  have h := Ideal.sub_mem _ lz lx
  rw [sub_sub_sub_cancel_left] at h
  simpa only [Tags.integralDepth, d, mul_div_cancel_right₀ _ pl.ne'] using h

open Anchor

variable {a : S.QuakeShape} {b : Banner l a} {K : Set S.clock.Color}
  {R : ℝ} {e : Episode I l a}

abbrev spire (e : Episode I l a) (b : Banner l a) (w : S.clock.Panel → ℝ) : Spire l :=
  ⟨e.r.v0.quake b.x, b.x, b.z, w⟩

lemma stays (valid : e.Valid b K) (w) :
    (spire e b w).Stays e.r.v0 := by
  refine ⟨rfl, ?_⟩
  have eq : e.r.v0.tag b.x = e.r.v0.tag b.z :=
    same_limit valid.valid.v (by simp [valid.partition.slots])
      (by simp [valid.partition.slots]) valid.same
  exact congrArg (FieldSetup.Scope.Quake.mk a) eq.symm

lemma twins (valid : e.Valid b K) (w) :
    ∀ᶠ i in e.U.f, (e.r.v i).quake (spire e b w).x = (e.r.v i).quake (spire e b w).y := by
  filter_upwards [valid.same] with i h
  exact congrArg (FieldSetup.Scope.Quake.mk a) h

lemma polar (e : Episode I l a) :
    e.polar = S.clock.bleed (e.r.s0.dab e.r.x ⊤ e.A) := by
  rw [Schedule.dab, map_sum]
  ext j
  rw [Finset.sum_apply]
  unfold Episode.polar
  apply Finset.sum_congr rfl
  intro d _
  rw [map_smul, ClockData.bleed_ink, Pi.smul_apply, smul_eq_mul, Pi.top_apply,
    WorkerSet.width_top, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Hint
