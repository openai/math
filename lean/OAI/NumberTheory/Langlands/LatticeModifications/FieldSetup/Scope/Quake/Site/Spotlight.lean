module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.AntiphonAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Uniform short-time frames for negative detectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site

open Traj Rates

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {s : Bool}

def backdrop (x : q.Site s) (a : ℕ) (d : S.Dial) (b : Option S.clock.Aux) :
    Env p (S.Idx b) where
  Λ := (x.traj d b).Λ
  g := x.plate.rung b (-a)
  b := x.plate.rung b a

def entry (x : q.Site s) (a : ℕ) (d : S.Dial) (b : Option S.clock.Aux)
    (j D : ℝ) : Entry p (S.Idx b) :=
  ⟨x.path d b j, x.backdrop a d b, D⟩

variable [HaveTrajectory]

theorem sep_entry {x y : q.Site s} {a : ℕ} {d : S.Dial} {K A σ j D D' : ℝ}
    (hx : (x.entry a d none j D).Ready K A)
    (h : ¬ x.Hidden y d a (100 * K) σ) :
    (x.entry a d none j D).Sep (y.entry a d none j D') K A σ := by
  constructor
  · unfold Hidden at h
    push Not at h
    unfold Env.dest
    rw [Period.mark_J0 _ hx.bounds.ok]
    exact h
  · apply hx.vol.trans
    change A * (x.plate.period d none (-a)).ml.vol ≤ A * (y.plate.period d none (-a)).ml.vol
    rw [l.heights.period_vol, l.heights.period_vol]

open MGL

def Lit (l : S.Scope p) (B : ℝ) (n a : ℕ) (D : Set (AutoSpace S.n F)) (K A : ℝ) : Prop :=
  ∀ {q : l.Quake} {s} (x : q.Site s), x.plate.Thick n → x.label ∈ D →
    ∀ t, Ordered p q.shape s t → ‖t‖ ≤ B → ∀ v b j, ∃ h,
      (x.entry a (S.dial t v) b j h).Ready K A

theorem spotlight (l : S.Scope p) (B : ℝ) (n : ℕ) :
    ∃ r, ∀ a ≥ r, ∃ A ≥ (1 : ℝ), ∀ D, IsCompact D →
      ∃ K₀, ∀ K ≥ K₀, Lit l B n a D K A := by
  obtain ⟨r, hr⟩ := l.heights.guarded B
  refine ⟨n + r, fun a ha ↦ ?_⟩
  let P := (p.val : ℝ) ^ a
  obtain ⟨U, hU⟩ := Set.finite_range (fun b ↦ (P * P) ^ Fintype.card (S.Idx b)) |>.bddAbove
  refine ⟨max 1 U, le_max_left .., fun D hD ↦ ?_⟩
  obtain ⟨L, hL, H, hH, hh⟩ := S.roofs.covers hD
  obtain ⟨C, hC, hp⟩ := l.heights.period_thick B n hL
  refine ⟨C * H * P, fun K hK q s x hx hD t ht hB v b j ↦ ?_⟩
  let d := S.dial t v
  have hm := hp hx hH (by change x.base.toAuto ∈ _; rw [toAuto_base]; exact hh hD) hB v b
  obtain ⟨h, hh', he⟩ := hr x.realized hx hB v ha b j
  have bounds : (x.entry a d b j h).E.Bounds (x.entry a d b j h).T h := ⟨rfl, he⟩
  refine ⟨h, ?_, ⟨?_, ?_⟩, ?_, hh', bounds⟩
  · exact l.kinematics.sane x.realized
      (l.kinematics.sorted (subset_closure ht) v).toReady b j
  · exact (hm (-a)).mono (by simpa using hK)
  · exact (hm a).mono (by simpa using hK)
  · unfold Env.dest
    rw [Period.mark_J0 _ bounds.ok]
    change (x.plate.period d b a).ml.vol ≤ _ * (x.plate.period d b (-a)).ml.vol
    rw [l.heights.period_vol, l.heights.period_vol, zpow_neg, zpow_natCast]

    have hp : 0 < P := by unfold P; have hv := p.property.pos; positivity
    have hi : (P * P) ^ Fintype.card (S.Idx b) ≤ max 1 U :=
      (hU (Set.mem_range_self b)).trans (le_max_right ..)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
    rw [← mul_pow]
    exact le_of_eq (congrArg (· ^ _) (show P * _ = P * P * (P⁻¹ * _) by
      rw [mul_assoc, ← mul_assoc P P⁻¹, mul_inv_cancel₀ hp.ne', one_mul]))

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
