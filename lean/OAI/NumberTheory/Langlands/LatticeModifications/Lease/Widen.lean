module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Cleared
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Auction

/-!
# Passing clearance from a tighter lease to a wider one

When the permitted region of assays for a lease is enlarged,
coverage looks harder to prove. But if the same forecast is already
paid for by the narrow region, while giving an upper bound for
the wide one, the envelopes agree exactly (in the aperture range,
in every macro viewport and every positive depth), and
the very same jets will suffice. (Weak notion of settlement:
this logic need not transfer strong individual delivery.)

Used to tighten just the fastest scanner cube before solving a point job
for Anchors.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open CategoryTheory.Langlands

open Filter Topology

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
  {sites : I → Type} {U : UFrame I}
  {c : Capsule C sites} {hc : c.Valid U}
  {L M : Lease c} {j a : ℝ}

/-- Conversely to `HasBox.bound`, bearing the envelope in each macro viewport
and having the correct rank certifies the jet. Use unit depth
(the viewport itself gives the raw depths we want). -/
lemma cert_of_tube_bound [U.CI] {K : ∀ i, Sb (gen _ (c.bundle i))}
    (rank : Tendsto (fun i => rk (K i) / c.unit i) U.f (𝓝 (L.r j)))
    (bound : ∀ v : Viewport U, v.Macro →
      L.HasBox hc v 1 j ∧ L.box hc v 1 j ≤ (c.sound v).tube v.W K (j * 1)) :
    L.job.JetCert U j K := by
  refine ⟨rank, ?_⟩
  -- Use the pose-indexed array criterion for captures. Price curve irrelevant here.
  let Z : Mid.Zone sites := ⟨L.area, fun _ => 0, continuous_const, monotoneOn_const⟩
  let b : Mid.Auction C U Z := ⟨c, hc, 1, one_pos⟩
  suffices b.Holds K j from this.captures

  intro d p hp budget
  let v := Viewport.ofWidth U d.t d.pos
  change c.Affordable U p at budget
  have inField : p.In U (L.field v 1) := by
    simp only [LotList.In, field, Set.mem_ofPred_eq, mul_one]
    exact hp
  obtain ⟨has, le⟩ := bound v d.macro'
  have le' := (Capsule.covers_parcel_iff.mp has.covers p budget inField).trans le
  have rate : (c.sound v).Rate K _ := rank
  have cv := (budget.shows hc v (j * 1)).gap (rate.shows v.W (j * 1))
  rw [gap_eq_zero.mpr le'] at cv

  -- On raw objects the same gap is the gap from bid to jet, since
  -- the window is sufficiently wide and the transition is monic.
  refine cv.congr' ?_
  filter_upwards [v.wide (j * 1)] with i hw
  have e : v.width i * (j * 1) = j * d.t i := by rw [mul_one, mul_comm]; rfl
  rw [e] at hw
  congr 1
  · rw [← b.pool_bid, parcelRaw_eq _ _ _ _ _ _ e hw]
    change gap _ (genTail _ (v.width i * (j * 1)) _) = _
    rw [e, genTail_of_le hw, Mor.gap_gc, (monic_up ..).pull_push]
  · change d.t i * c.unit i = (1 * c.unit i) * d.t i
    rw [one_mul, mul_comm]

/-- Enlarge the permitted region of assays in a cleared lease. -/
lemma Cleared.widen [U.CI]
    (narrow : L.Cleared hc a)
    (area : ∀ᶠ i in U.f, ∀ t, L.area i t ⊆ M.area i t)
    (forecast : L.r = M.r)
    (roof : ∀ v : Viewport U, v.Macro → M.Roof hc v) :
    M.Cleared hc a := by
  have eq (v) (hv : Viewport.Macro v) {d j} (hd : 0 < d) (hj : j ∈ Set.Ioo 0 a) :
      L.box hc v d j = M.box hc v d j := by
    have sky : L.sky v d ⊆ M.sky v d :=
      U.sees_subset_iff.mpr (area.mono fun _ h _ hx => h _ hx)
    have paid := narrow.paid v hv hd hj
    refine eq_of_le_of_rk_ge (paid.has.extend ((roof v hv).has hd _) sky) ?_
    rw [paid.len, forecast]
    exact (roof v hv).upper hd hj.1.le
  exact {
    continuous := by rw [← forecast]; exact narrow.continuous
    mono := by rw [← forecast]; exact narrow.mono
    paid := fun v hv _ hd _ hj =>
      ⟨(roof v hv).has hd _, by rw [← eq v hv hd hj, (narrow.paid v hv hd hj).len, forecast]⟩
    witness := by
      intro j hj
      obtain ⟨K, cert⟩ := narrow.witness hj
      refine ⟨K, cert_of_tube_bound (hc := hc) ?_ (fun v hv => ⟨(roof v hv).has one_pos _, ?_⟩)⟩
      · rw [← forecast]
        exact cert.rank
      · rw [← eq v hv one_pos hj]
        exact (narrow.paid v hv one_pos hj).has.bound hv one_pos cert
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
