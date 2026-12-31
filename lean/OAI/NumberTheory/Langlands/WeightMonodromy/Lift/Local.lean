module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Precise
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Packet
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tail.Raw

/-!
# Local arithmetic interpolation

This finishes the local proof from a frame and the local-field
and FF inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

open FF Filter

variable {p : ℕ} [Fact p.Prime]

private lemma room (r : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ h ≥ k, ∀ i < r,
      (p:ℝ)^i * (C * radius p h) ≤ pRad p ((h:ℝ)/2) := by
  obtain ⟨d, hd⟩ := exists_le_pRad p ((p:ℝ)^r * C)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-2*d))]
    with k hk h hh i hi
  have e : radius p h = pRad p h := by
    rw [radius, pRad, Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_natCast, inv_pow]
  have bound : (p:ℝ)^i * C ≤ pRad p d :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (FF.one_lt_p p).le hi.le) hC).trans hd
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right bound (radius_pos p h).le).trans ?_
  rw [e, ← pRad_add, pRad_le_pRad]
  have hh' : (k:ℝ) ≤ h := by exact_mod_cast hh
  linarith

variable [Theory] [WittData]

lemma map_ref (w : ℕ) (a : ℤ_[p]) :
    Tail.wmap p (refWord w a) = (a : ℚ_[p]) • FF.mu p (Cp p) tail ^ w := by
  rw [refWord, map_mul, map_pow, Tail.wmap, B.ofWitt_algebraMap, mu, map_sub,
    B.ofWitt_teichmuller, map_one, Algebra.smul_def, mul_comm]
  rfl

variable [Theta] [TLaws] [Divisors] [LocalInput p] {w c : ℕ}

lemma Shadow.packets {A : inertia p → ℤ_[p]} (S : Shadow w c A)
    (m : Model p) (r : ℕ)
    (mark : ∀ g g' : inertia p, (g : Gp p) • m.pi = (g' : Gp p) • m.pi →
      PadicInt.toZModPow r (A g) = PadicInt.toZModPow r (A g')) :
    ∀ᶠ k : ℕ in atTop, ∀ H N, Nonempty (Packet A m r w c k H N) := by
  obtain ⟨C, hC, hp⟩ := S.precise m r mark
  let D := C + 1
  have one : 1 ≤ D := le_add_of_nonneg_left hC
  filter_upwards [hp, room (p := p) r (zero_le_one.trans one)] with k hk hr H N
  obtain ⟨f, app, test⟩ := Tail.raw S.good (radius_pos p H) N
  refine ⟨⟨f, app, ?_⟩⟩
  intro y lo hi g e
  obtain ⟨a, ha, close⟩ := hk y lo g e
  have bd := (radius_pos p y.h).le
  rw [← map_ref] at close
  have good := test y (refWord w a) (D * radius p y.h)
    (((radius_strictAnti p).antitone hi).trans (le_mul_of_one_le_left bd one))
    (close.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) bd))
  exact Far.trans (fun i hi => (good i).trans (hr _ lo i hi)) (far_ref ha)

lemma via_shadow {ι : Type} [Finite ι] {A : inertia p → ι → ℤ_[p]}
    (hc : 1 < c)
    (h : ∀ i, Nonempty (Shadow w c (fun g => A g i))) : CanLift A w c := by
  intro r m mark
  have packs : ∀ᶠ k in atTop, ∀ i H N,
      Nonempty (Packet (fun g => A g i) m r w c k H N) :=
    eventually_all.mpr fun i =>
      (h i).some.packets m r fun g g' e => mark g g' e i
  obtain ⟨k, hk, hm, hpack⟩ :=
    ((eventually_ge_atTop c).and (m.eventually_separated.and packs)).exists
  refine ⟨k, hk, fun H => ?_⟩
  filter_upwards [eventually_ge_atTop (r+H)] with N hN
  exact chart hc hk hm hN (fun i => (hpack i H N).some)

/-- Local interpolation for matrices. -/
theorem via_frame [ScalarTheory] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ZpMatRep p (Gp p) ι) (b : Frame M.qp w) (hw : w ≠ 0) :
    ∃ c ≥ 4, MatrixCanLift (fun g : inertia p => M g) w c := by
  obtain ⟨c, hc, h⟩ := Frame.shadows M b hw
  exact ⟨c, hc, fun _ _ L => via_shadow (by omega) fun i => h (L i)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
