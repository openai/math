module

public import OAI.NumberTheory.Langlands.Fr.ObservationAPI
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.Tits.BusemannPairing

/-!
# Recession for observed rays

Consequences of the observation API. In particular the unequal-times
polarization yields exact charges against reference rays; then a second
limit gives the pairing of directions. This packages the local part of
`axes:merge`.
-/

public section
namespace OAI.NumberTheory.Langlands.Fr.Pickup

open EN _root_.Filter Topology

variable {p : Nat.Primes} {G : Geo finiteKit} {A : Lab finiteKit}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Pickup p G A ι}
    {M N K : ℝ → Fr p ι} {w t : ℝ}

theorem Receives.common (h : P.Receives M) (hn : ∀ t, SubTo t M N) :
    P.Common M N := ⟨_, h, fun _ => .refl _, hn⟩

theorem Receives.common_self (h : P.Receives M) : P.Common M M :=
  h.common (fun _ => .refl _)

theorem Common.symm (h : P.Common M N) : P.Common N M :=
  let ⟨K, hk, l, r⟩ := h
  ⟨K, hk, r, l⟩

namespace Laws

private theorem limit_affine (a b : ℝ) :
    Tendsto (fun s => (a * s + b) / s) atTop (𝓝 a) := by
  have h := (tendsto_const_nhds (x := b)).div_atTop tendsto_id
  simpa only [add_zero] using (h.const_add a).congr' (f₂ := fun s => (a * s + b) / s) (by
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [id_eq, add_div, mul_div_cancel_right₀ _ hs.ne'])

theorem limit_overlap (P : Pickup p G A ι) (M N : ℝ → Fr p ι) (w t : ℝ) :
    Tendsto (fun s => w * P.overlap M N s t / s) atTop (𝓝 (w * twin P.g M N t)) := by
  refine (limit_affine _ (w * P.overlap M N 0 t)).congr fun s => ?_
  unfold overlap
  ring

variable (k : P.Laws w)
include k

theorem twin_le (h : P.Receives M) (h' : P.Receives N) (ht : 0 ≤ t) :
    w * twin P.g M N t ≤ -(P.dir M).busemann 0 (P.Z N t) := by
  refine le_of_tendsto_of_tendsto (limit_overlap ..) (Tits.tendsto_neg_busemann ..) ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [k.ray h (ht.trans hs)]
  exact div_le_div_of_nonneg_right (k.overlap_le h h' ht hs) (ht.trans hs)

theorem twin_eq (h : P.Receives M) (h' : P.Receives N) (hc : P.Common M N) (ht : 0 ≤ t) :
    -(P.dir M).busemann 0 (P.Z N t) = w * twin P.g M N t := by
  refine tendsto_nhds_unique (Tits.tendsto_neg_busemann ..)
    ((limit_overlap ..).congr' ?_)
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [k.ray h (ht.trans hs), k.overlap_eq h h' hc ht hs]

theorem tendsto_twin (h : P.Receives M) (h' : P.Receives N) (hc : P.Common M N) :
    Tendsto (fun t => w * twin P.g M N t / t) atTop
      (𝓝 (pairing (P.dir M) (P.dir N))) := by
  have l := ((P.dir M).tendsto_pairing (P.dir N) 0).neg
  rw [neg_neg] at l
  refine l.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [k.ray h' ht, ← neg_div, k.twin_eq h h' hc ht]

theorem pairing_sub (h : P.Receives M) (h' : P.Receives N) (hn : ∀ t, SubTo t M N) :
    pairing (P.dir M) (P.dir N) = w * rate P.g N := by
  refine tendsto_nhds_unique (k.tendsto_twin h h' (h.common hn))
    ((limit_affine _ 0).congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [k.twin_sub h.toInside h'.toInside ht (hn t)]
  ring

theorem pairing_orth (h : P.Receives M) (h' : P.Receives N) (hc : P.Common M N)
    (ho : ∃ C, ∀ t : ℝ, 0 ≤ t → twin P.g M N t ≤ C) :
    pairing (P.dir M) (P.dir N) = 0 := by
  obtain ⟨C, hC⟩ := ho
  have bound (a : ℝ) : Tendsto (fun t => w * a / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have l := k.tendsto_twin h h' hc
  have hw := k.player.model.pos.le
  refine le_antisymm (le_of_tendsto_of_tendsto l (bound C) ?_)
    (le_of_tendsto_of_tendsto (bound (twin P.g M N 0)) l ?_)
  · filter_upwards [eventually_ge_atTop 0] with t ht
    gcongr; exact hC _ ht
  · filter_upwards [eventually_ge_atTop 0] with t ht
    gcongr; exact k.twin_mono h.toInside h'.toInside le_rfl ht

theorem splice (h : P.Receives M) (h' : P.Receives N) (hk : P.Receives K)
    (s : Splice P.g M N K) :
    pairing (P.dir M) (P.dir N) = 0 ∧ P.dir K = coneAdd (P.dir M) (P.dir N) := by
  have ho := k.pairing_orth h h' ⟨_, hk, s.sub_left, s.sub_right⟩ s.orth
  exact ⟨ho, eq_coneAdd
    (by rw [ho, pairing_self, k.speed h, add_zero, k.pairing_sub hk h s.sub_left])
    (by rw [ho, pairing_self, k.speed h', zero_add, k.pairing_sub hk h' s.sub_right])
    (by simp [ho, k.speed h, k.speed h', k.speed hk, s.rate_join, mul_add])⟩

variable {C : Type} [MetricSpace C] [Zero C] {R : SunMap C (State G A)} {x y : C}

theorem J_le (h : P.Receives M) (h' : P.Receives N) (hx : R.dir x = P.dir M)
    (ht : 0 ≤ t) : w * twin P.g M N t ≤ R.J x (P.Z N t) := by
  rw [SunMap.J, hx]
  exact k.twin_le h h' ht

theorem J_eq (h : P.Receives M) (h' : P.Receives N) (hc : P.Common M N)
    (hx : R.dir x = P.dir M) (ht : 0 ≤ t) :
    R.J x (P.Z N t) = w * twin P.g M N t := by
  rw [SunMap.J, hx]
  exact k.twin_eq h h' hc ht

variable [CAT0Cone C]

theorem dir_iff (h : P.Receives M) : R.dir x = P.dir M ↔
    ∀ t : ℝ, 0 < t → R (dilate t x) = P.Z M t := by
  refine ⟨fun hx t ht => by rw [← R.dir_ray, hx, k.ray h ht.le], fun hx => ?_⟩
  apply dist_le_zero.mp
  apply le_of_tendsto ((R.dir x).tendsto_ratio _ 0 0)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [R.dir_ray, k.ray h ht.le, hx t ht, dist_self, zero_div]

theorem norm_of_dir (h : P.Receives M) (hx : R.dir x = P.dir M) :
    dist x 0 ^ 2 = w * rate P.g M := by
  rw [← R.dir_speed, hx, k.speed h]

/-- Local merge lemma with exact recovery on `x,y`. -/
theorem merge (h : P.Receives M) (h' : P.Receives N) (hk : P.Receives K)
    (s : Splice P.g M N K)
    (hx : R.dir x = P.dir M) (hy : R.dir y = P.dir N)
    (hd : dist (R.dir x) (R.dir y) = dist x y) :
    pairing x y = 0 ∧ R.dir (coneAdd x y) = P.dir K := by
  obtain ⟨ho, he⟩ := k.splice h h' hk s
  rw [← hx, ← hy] at ho he
  rw [pairing, R.dir_speed, R.dir_speed, hd] at ho
  refine ⟨ho, ?_⟩
  rw [he, coneAdd, R.dir_dilate, interp_of_dist_eq R.dir R.dist_dir_le hd]
  rfl

end Laws
end OAI.NumberTheory.Langlands.Fr.Pickup

namespace OAI.NumberTheory.Langlands.EN.SunMap

theorem recover {X Y : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
    [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y] (R : SunMap X Y) (x y : X)
    (h : ∀ d : ℝ, (∀ t : ℝ, 0 < t → dist (R (dilate t x)) (R (dilate t y)) ≤ t * d) →
      dist x y ≤ d) :
    dist (R.dir x) (R.dir y) = dist x y := by
  refine le_antisymm (R.dist_dir_le x y) (h _ fun t ht => ?_)
  rw [← R.dir_ray, ← R.dir_ray]
  exact Tits.dist_ray_le _ _ 0 ht.le

end OAI.NumberTheory.Langlands.EN.SunMap
