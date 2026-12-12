module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.DirectedCompletion
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation

/-!
# W structure on whole amplification

`Whole.bowl` gives the basic properties of the C amplification
with W interpolation (using `InterpolationSystem`, `Pools`). Also simultaneous
approximation with clipping (using `Amplification`) and
`Whole.Gauge`, recording some compatibilities of the metric,
lattice and volume with W circles, inherited from PeriodRelations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole
open OAI.NumberTheory.Transcendence.Schanuel Circuit ShiftedLattice CAT
open SurfaceEnergy Supply

section

variable (Y : Type*) [Lattice Y] [Book Y] [MetricSpace Y] [WSpace Y]

structure Gauge : Prop where
  formula (x y : Y) (r : ℝ) :
    call x y r = vol (x ⊔ shift y (-r)) - vol x
  strip (x y : Y) (r : ℝ) :
    Strip x y r ↔ call x y r ≤ 0 ∧ call y x r ≤ 0
  tester : Tester (call (X := Y))
  vol : WMap (vol : Y → ℝ)
  shift (r : ℝ) : WMap (fun x : Y => shift x r)

lemma gauge [Priced Y] [CompleteSpace Y] [WOrder Y] : Gauge Y where
  formula x y r := by rw [call_eq_gap, sup_comm]; rfl
  strip x y r := by
    have h (a b : Y) : call a b r ≤ 0 ↔ call a b r = 0 :=
      ⟨fun e => e.antisymm (call_nonneg ..), fun e => e.le⟩
    rw [h, call_eq_zero, h, call_eq_zero, and_comm]
    rfl
  tester := {
    continuous := by fun_prop
    average u v r := call_wCenter_le_integral u v r.continuous
    anti := call_anti
    self x := le_of_eq (by simp)
  }
  vol := {
    continuous := continuous_vol
    map u v h := by rw [vol_wCenter]; simp_rw [h]; rfl
  }
  shift := wMap_shift

end

variable {ι : Type}

section

variable [OperatorBounds] [Stabilize.{1,1}]
  {C : PriceSystem ι} {S : Mask (Safe C.mood)} {L : Nook C S}
  {I : L.D → Type 1} [∀ d, Infinite (I d)] {A : Safe C.mood}

lemma Amplification.basic (h : Amplification) : Basic C L I A := by
  obtain ⟨_,_,g,_⟩ := h
  exact g C L I A

/-- Any finite tuple can be approximated by good presentations,
simultaneously, on a common tray. -/
lemma simultaneous {K : Type*} [Finite K] (x : K → Whole C L I A)
    {ε : ℝ} (h : 0 < ε) :
    ∃ (t : Tray L.reg I) (y : K → Hall C (A ◇ t.reg)),
      (∀ k, (y k).val.Good) ∧ (∀ k, dist (x k) (place C L t (y k)) < ε) := by
  let P := port C L I A
  choose s a ha using fun k => show ∃ (t : Tray L.reg I) (y : Hall C (A ◇ t.reg)),
      dist (x k) (place C L t y) < ε / 2 from by
    obtain ⟨_,⟨t,y,rfl⟩,d⟩ := P.dense.exists_dist_lt (x k) (half_pos h)
    exact ⟨_,_,d⟩
  obtain ⟨t,le⟩ := Finite.exists_le s
  let b k := Tray.pad (shelf C L).pad (le k) (a k)
  choose y good approx using fun k => Zone.dense.exists_dist_lt (b k) (half_pos h)
  refine ⟨t,y,good,fun k => lt_of_le_of_lt (dist_triangle _ (place C L t (b k)) _) ?_⟩
  rw [(iso_place C L t).dist_eq, place_pad]
  simpa only [add_halves] using add_lt_add (ha k) (approx k)

/-- The same within the origin bounds (using `Basic.clipped`). -/
lemma Amplification.seek (h : Amplification) {K : Type*} [Finite K]
    {x : K → Whole C L I A} {r : ℝ} (b : ∀ k, Strip (x k) (o C L I A) r)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ (t : Tray L.reg I) (y : K → Hall C (A ◇ t.reg)),
      (∀ k, (y k).val.Good) ∧
      (∀ k, Strip (y k) (hallO C (A ◇ t.reg)) r) ∧
      (∀ k, dist (x k) (place C L t (y k)) < ε) := by
  obtain ⟨t,y,g,d⟩ := simultaneous x hp
  have c k := h.basic.clipped _ (b k) t (y k) (g k)
  exact ⟨t,_,fun k => (c k).1,fun k => (c k).2.1,
        fun k => lt_of_le_of_lt (c k).2.2.2 (d k)⟩

end

open Presentation ThermalPrice
variable [InterpolationSystem] {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {S : Mask (Safe b.arch)} [Mask.Full S]
  (L : Nook (.arch b s p) S) (I : L.D → Type 1) (A : Safe b.arch)
local notation "C" => PriceSystem.arch b s p

instance [Pools.{1,1,1}] : PureSpace (Whole C L I A) :=
  (Pools.limits ((table C L).port I A) (table C L).w_put).pure

structure Bowl : Prop extends Seating C L I A where
  disk : DiskSpace (Whole C L I A)
  pure : PureSpace (Whole C L I A)
  order : WOrder (Whole C L I A)
  gauge : Gauge (Whole C L I A)
  w_put (t : Tray L.reg I) : WMap ((table C L).put (A := A) t)
  w_base : WMap ((table C L).base (A := A) I)
  w_focus (t : Tray L.reg I) : WMap ((table C L).focus (A := A) t)
  w_move {J} (f : Rename I J) : WMap ((table C L).move (A := A) f)
  w_gate {B} (g : A ⇝ B) : WMap ((table C L).gate (I := I) g)
  w_tensor (B : Safe b.arch) {J K} {f : Rename I K} {g : Rename J K}
    (h : Separate f g) : WMap₂ ((table C L).tensor (A := A) (B := B) h)

theorem bowl [Pools.{1,1,1}] [∀ d, Infinite (I d)] : Bowl L I A where
  toSeating := seating ..
  disk := inferInstance
  pure := inferInstance
  order := inferInstance
  gauge := gauge _
  w_put t := (table C L).w_put t
  w_base := (table C L).w_base
  w_focus t := (table C L).w_focus t
  w_move f := (table C L).w_move f
  w_gate g := (table C L).w_gate g
  w_tensor _ _ _ _ _ h := (table C L).w_tensor h

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole
