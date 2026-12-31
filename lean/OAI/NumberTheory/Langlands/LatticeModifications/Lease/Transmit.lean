module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.RawLeak

/-!
# Paid descent via secants

The certificate here (`Relay`) can vary with tolerance η.
A crucial feature is comparing *two* depth scopes, one shallow
(geometry supplies payment) and one arbitrary macro/long.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Filter PointJob
open scoped Topology

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
  {sites : I → Type} {c : Capsule C sites}
  {L : Lease c} {U : UFrame I} {hc : c.Valid U}
  {v : Viewport U} {d j : ℝ}

lemma Paid.rawQuote [U.CI] (p : L.Paid hc v d j) (hd : 0 < d) :
    L.job.RawQuote U (fun i => v.width i*d) j (∫ s in (0:ℝ)..j, L.r s) := by
  have := p.has.rawQuote hd
  rwa [p.len,mul_div_cancel_left₀ _ hd.ne'] at this

/-- Approximate sensor and payment at all depths on an enlarged
lease. After leakage its price equals the price on the original. -/
structure Relay (L : Lease c) (U : UFrame I) (j η : ℝ) where
  sites : I → Type
  cap : Capsule C sites
  valid : cap.Valid U
  W : Lease cap
  roof {v : Viewport U} : v.Macro → W.Roof valid v
  paid {v : Viewport U} : v.Macro → ∀ d > 0, W.Paid valid v d j
  rent : W.r = L.r
  sensor : ∃ K, W.job.Small U j K η ∧ W.job.Captures U j K η
  leak : ∀ i, Leak (cap.bundle i)
  net {D R} : (∃ δ > 0, ∀ᶠ i in U.f, δ ≤ D i) →
    L.job.RawQuote U D j R → W.job.NetQuote U leak D j R

variable [U.CI]

private lemma Relay.secant {η} (F : Relay L U j η)
    {s : Viewport U} {D} (hw : s.width = 1) (hD : 0 < D)
    (h : L.Paid hc s D j)
    (hv : v.Macro) (hd : 0 < d) (roof : L.Roof hc v)
    {x} (hx : 0 ≤ x) (hxj : x < j)
    (low : ∀ᶠ i in U.f, (j-x)*D ≤ j*(v.width i*d)) :
    (j-x) * ((∫ a in (0:ℝ)..j, L.r a) - rk (L.box hc v d j) / d - η*j) ≤
      j * ((j-x)*(L.r j + η - L.r x) + η*j) := by
  have hs : s.Macro := ⟨1,one_pos,by simp [hw]⟩
  have shr := h.rawQuote hD
  have sh := ((F.roof hs).paid_down hD hx hxj.le (F.paid hs D hD)).rawQuote hD
  simp only [hw,Pi.one_apply,one_mul] at shr sh
  obtain ⟨_,sm,cap⟩ := F.sensor
  have de : ∃ δ > 0, ∀ᶠ i in U.f, δ ≤ v.width i * d := by
    obtain ⟨b,hb,w⟩ := hv
    exact ⟨_,mul_pos hb hd,w.mono fun _ g => mul_le_mul_of_nonneg_right g hd.le⟩
  have t := transmit hx hxj hD low sh ((F.paid hv d hd).rawQuote hd)
    (F.net ⟨D,hD,by simp⟩ shr) (F.net de ((roof.has hd j).rawQuote hd)) sm cap
  rw [show F.W.job.r = F.W.r from rfl,F.rent] at t
  refine t.trans (mul_le_mul_of_nonneg_left ?_ (hx.trans hxj.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (roof.continuous.intervalIntegrable 0 x) (roof.continuous.intervalIntegrable x j)]
  have hr : (j-x)*L.r x ≤ ∫ a in x..j, L.r a := by
    simpa using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hxj.le
      (intervalIntegrable_const (c := L.r x)) (roof.continuous.intervalIntegrable x j)
      (fun _ hy => roof.mono hx (hx.trans hy.1) hy.1)
  linarith only [hr]

lemma Roof.transmit (roof : L.Roof hc v)
    (hj : 0 < j)
    (relay : ∀ η > 0, Nonempty (Relay L U j η))
    (shallow : ∃ s : Viewport U, s.width = 1 ∧ ∃ D > 0, L.Paid hc s D j)
    (hv : v.Macro) (hd : 0 < d) :
    L.Paid hc v d j := by
  obtain ⟨s,hw,D,hD,h⟩ := shallow
  obtain ⟨b,hb,hb'⟩ := id hv
  let shortfall := (∫ a in (0:ℝ)..j, L.r a) - rk (L.box hc v d j) / d
  suffices shortfall ≤ 0 from roof.paid hd hj.le ((le_div_iff₀' hd).mp (sub_nonpos.mp this))
  have ct : Continuous (fun x => j*(L.r j - L.r x)) :=
    continuous_const.mul (continuous_const.sub roof.continuous)
  suffices shortfall ≤ j*(L.r j - L.r j) by simpa using this
  refine ge_of_tendsto (ct.continuousWithinAt (s := Set.Iio j)) ?_
  have low : ∀ᶠ x in 𝓝[<] j, (j-x)*D ≤ j*(b*d) := by
    have ct : Continuous (fun x => (j-x)*D) := by fun_prop
    exact ct.continuousWithinAt.tendsto.eventually (ge_mem_nhds (by simp; positivity))
  filter_upwards [low, eventually_nhdsWithin_of_eventually_nhds (le_mem_nhds hj),
    eventually_mem_nhdsWithin] with x hl hx hxj
  change x < j at hxj
  let lhs η := (j-x)*(shortfall-η*j)
  let rhs η := j*((j-x)*(L.r j + η - L.r x) + η*j)
  have t : lhs 0 ≤ rhs 0 := by
    have cl : Continuous lhs := by unfold lhs; fun_prop
    have cr : Continuous rhs := by unfold rhs; fun_prop
    refine le_of_tendsto_of_tendsto
      (cl.continuousWithinAt (s := Set.Ioi 0)) cr.continuousWithinAt
      (eventually_mem_nhdsWithin.mono fun η hη => ?_)
    obtain ⟨F⟩ := relay η hη
    exact F.secant hw hD h hv hd roof hx hxj (hb'.mono fun _ h => hl.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hd.le) hj.le))
  simp only [lhs,rhs] at t
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hxj)
  linarith only [t]

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
