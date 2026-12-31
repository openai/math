module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel.Deposit
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Wider

/-!
# The standalone positive-displacement bound

Approximate at higher apertures and deposit at long depth; then
contract the depth, then the aperture. The `focus` input is for
the radial coverage rule.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Wall Filter _root_.Topology ClockData.PeakWidth

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {d : PeakRent s}
  {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {r : Station I l y} {A : Badges} {a : Airspace s}
  {Ω : Mask S} {hΩ : Set.Nonempty (Ω : Set (Offset S.n F))}
  {v : Viewport U} {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  {B : Surface (U.Sky (r.poses A)) E} [Roofs]

lemma secant (h : Swivel r A a)
    (lim : Venue.Limit U A.slots r.v r.v0)
    (one : ∀ i, v.width i = 1) (rich : B.Rich (r.Home U A)) {M : ℝ} (hM : 0 ≤ M)
    {z} (wide : d.Wide z) {t : ℝ} {x : E}
    (focus : ∀ t' > t, ∀ c, B.Covers c
      (r.inlet A v (r.Home U A) s.x s.y s.w t' Ω) (fun _ => ap z * t') → x ≤ c)
    (supply : ∀ y, d.Wide y → total y = total z → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ P : Dome (l.imprint hΩ) a.fan,
        a.Bright P n (ap y) 0 ∧
        TailLE ((h.roll Ω Ω).bid B (a.post P n (ap y) 0)) ⊥ (M * (raw s.w y + ε))) :
    TailLE x ⊥ (M * raw s.w z) := by
  intro b hb
  have conv : Tendsto (fun ε => b * (M * (raw s.w z + ε + ε))) (𝓝[>] 0)
      (𝓝 (b * (M * raw s.w z))) := by
    have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (((t.const_add (raw s.w z)).add t).const_mul M).const_mul b
  refine ge_of_tendsto conv (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  obtain ⟨y,hy,htot,hyz,le⟩ := wider h.valid.sane wide hε
  have lim' : Tendsto (fun n => ap y * (yaw n : ℝ)) atTop (𝓝 (ap y)) := by
    simpa using yaw_tendsto.const_mul (ap y)
  obtain ⟨n,le',gt,P,hp,u⟩ := ((lim'.eventually (le_mem_nhds hyz)).and
    ((h.valid.depth_tendsto.eventually (eventually_gt_atTop t)).and
      (supply y hy htot ε hε))).exists
  have q := focus (a.depth n) gt _
    ((h.deposit (k := Ω) (fun _ hw => hw) lim one rich hp).down (fun _ _ => by
      unfold Airspace.advance
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right le' (h.valid.depth_pos n).le))
  exact ((u.le q le_rfl).mono
    (mul_le_mul_of_nonneg_left (by gcongr) hM)) b hb

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
