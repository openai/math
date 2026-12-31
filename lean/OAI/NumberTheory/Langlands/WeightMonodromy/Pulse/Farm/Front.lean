module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Farm
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Wick
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail.Layer
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Join

/-!
# The two-row front slice

The main row is a direct segment, unshifted. It costs an extra
marker-band fee (beyond sensor costs), but at the exit we also
have a marker-band reading. To reclaim the appropriate share
in the price, we throw in a second, colder, row, and use the cost
of upgrading from a cold scalar reading to a full scalar. In
the price calculation both rows look unshifted; the second one's
shift actually comes from multiplying its drives all by the
prime, so we need it to use chain length precisely j.

Chronology in this file:
* Construct main.
* Combine main with an arbitrary suitable cold clean row.
* Setup of cold clean row (in particular cold profit).
* Full shifted assembly.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField MT Chain
open Real hiding Angle

namespace Farm

variable {W : Web} {K : GField} {P : Farm W K} {T : Rail P.X}
  {I : Band K.G} {w f : ℝ} {s t : Set ℕ}

variable [FineWeb W]

lemma build_main [PackingAPI] (h : P.Open) (hc : P.Leaf P.k I w f) :
    P.Plan 0 1 (P.width P.k w) (P.main I f) := by
  let T := hc.toCrew.rail h
  intro t ht
  obtain ⟨s,hs,hst⟩ := leave_space ht
  obtain ⟨a,b,hl,wa,wb⟩ := T.layer h.source hs hc.reps
  have hin := hl.toInput
  obtain ⟨d,z,hd,uz,wz,hz⟩ := hc.toCrew.cast h hst hin wa wb
  let x : Burst W K :=
    ⟨markerDeal (P.S.box I 1 (P.fuel P.k)) (∑ j, b j) f, T.clean W 1 a b⟩
  let y : Burst W K := ⟨x.deal+d,z⟩
  have hx : x.Good s :=
    ⟨hc.quote.good (h.uniform I _) hin.drive.uses_sum
      (Fits.sum (fun j _ => (wb j).mono (w_le W w)) (by simpa using h.cnt T)),hin.uses _⟩
  have worth : credit P.X W K P.H 0 ≤ price W.δ (x.req P.H 1) := by
    apply le_trans (hl.base h.temp)
    exact PriceAPI.mono W.nonneg (hx.req _ _) (fun _ hp => T.warm_dig_clean.mp hp.2)
  have peel : x.Peel y s t P.H 1 (P.cost P.k) := by
    refine ⟨⟨d,rfl,hd⟩,uz,?_⟩
    rintro M ⟨-,hp⟩
    rw [Burst.dig,Burst.dig,← map_sub]
    exact (hz _ _ (hd.good.claim M hp)).peel_exact hin _ h.nonneg
  refine ⟨y,⟨Nat.zero_le _,peel.good hx,Burst.clear_none,?_⟩,wz,?_⟩
  · have hb : x.deal.budget = f + I.mass * chi W.δ (P.fuel P.k) :=
      congrArg (f + ·) (h.ready.marker_fee I (h.fuels _) W.z)
    apply le_trans _ (peel.gain hx)
    rw [Burst.gain,hb,bill_zero,bill,Nat.cast_one,main,layerLoss]
    rw [credit,sub_zero] at worth
    linarith only [worth]
  · rintro i M ⟨hx,hd⟩
    apply hc.toCrew.activate h (hz _ _ hd) hin (le_refl 1) (mul_one _).ge
    rw [ramp_one]
    exact hx

def marker (P : Farm W K) := P.S.box P.J 1 P.H W.z

def claim (P : Farm W K) (y : Burst W K) : Ctx (W.B W.z) :=
  y.deal.pool ⊓ fun M => M.Ear P.marker y.out

lemma uses_claim {y : Burst W K} (hy : y.Good s) :
    UsesCtx s (P.claim y) :=
  hy.good.pool.inf (UsesCtx.ear hy.uses)

/-- Add clean cold to unshifted main. In the combined price we
have a box reading on the sum by the scalar reading and zoom
precision; subtract the automatic one on main. -/
lemma combine (h : P.Open) {x y : Burst W K} {c g}
    (hx : x.Polar s P.H 0 1 c) (hit : x.Hits P.target)
    (hy : y.Good t) (profit : y.deal.budget + g ≤ price W.δ (P.claim y))
    (hd : Disjoint s t) :
    (x+y).Polar (s ∪ t) P.H 0 1 (c-g) := by
  have ha := hx.good.merge hy
  have eq : price W.δ (P.claim y) + price W.δ (x.req P.H 1) ≤
      price W.δ ((x+y).req P.H 1) := by
    apply PriceAPI.decouple W.nonneg (ha.req _ _) (uses_claim hy) (hx.good.req _ _) hd.symm
    · rintro M ⟨⟨px,py⟩,warm⟩
      have ea : M.Ear P.marker (x.out + y.out) :=
        ((ear_depth (Echo.MeterAPI.low M ha.uses)).mpr warm).mono
          (h.ready.box_depth h.short 1 h.nonneg)
      have ex : M.Ear P.marker x.out :=
        (hit _ M (hx.good.good.claim M px)).mono (box_le_ramp _ _ h.pos _ _)
      exact ⟨py,by simpa only [add_sub_cancel_left] using ear_sub ea ex⟩
    · rintro M ⟨⟨px,-⟩,warm⟩ hot
      rw [Burst.dig_add] at warm
      exact ⟨px,warm.left (hot (hy.uses_dig _) _)⟩
  refine ⟨Nat.zero_le _,ha,Burst.clear_none,?_⟩
  have b := hx.bound
  rw [Burst.gain] at *
  rw [Burst.deal_add, Deal.budget_add]
  linarith only [profit,b,eq]

/-- Score the clean cold row (before payment of padded and cast
costs). Core lower bound: cold ignition heats its output to the
appropriate scalar. Together with the marker, the upgrade is cheap
and the resulting price is known. -/
lemma cold_profit (h : P.Open)
    {a b : T.Row K} (hl : T.Layer W s a b)
    (le : P.ignition T.m ≤ P.H) :
    let y : Burst W K := ⟨T.ignition W a (P.ignition T.m), T.clean W 1 a b⟩
    y.Good s ∧
      y.deal.budget + (credit P.X W K P.H (P.ignition T.m)
        + P.dues T.m - bill W K P.H 1) ≤ price W.δ (P.claim y) ∧
      ∀ i M, y.deal.ask i M →
        ∀ j, Warm M (anchorHeat P.X T.m P.k 1 P.H) (a j) := by
  intro y
  have nn : 0 ≤ P.cold T.m := Slots.slope_nonneg _ h.nonneg _
  have he : P.cold T.m ≤ P.H := Slots.slope_le _ h.nonneg _
  have ne : 0 ≤ P.ignition T.m := mul_nonneg nn (exp_pos _).le
  have st : boost P.X T.m (P.cold T.m) / ratio P.X = T.start (P.ignition T.m) := by
    unfold boost Rail.start ignition
    ring
  have lit (i M) (hm : y.deal.ask i M) (j) :
      Warm M (boost P.X T.m (P.cold T.m) / ratio P.X) (a j) := by
    rw [st]
    exact hl.lit hm j
  have hy : y.Good s :=
    ⟨Rail.ignition_good hl.anchor ne,hl.toInput.uses _⟩
  refine ⟨hy,?_,?_⟩
  · let E := P.marker ⊔ depth (W.B W.z) K W.p 1 (P.cold T.m)
    have cap : E ≤ depth (W.B W.z) K W.p 1 P.H :=
      sup_le (h.ready.box_depth h.short 1 h.nonneg) (depth_mono le_rfl nn he)
    have fee : E.fee W.δ = P.dues T.m := h.ready.overlay_marker h.short nn he
    have read (M) (hc : P.claim y M) : M.Ear E y.out := by
      apply hc.2.sup
      have r := hl.toInput.rise (boost_nonneg T.large nn _)
        (lit _ _ (hy.good.claim M hc.1)) 1
      rw [trail_boost T.large] at r
      exact (ear_depth (Echo.MeterAPI.low M hy.uses)).mpr (r.digits ..)
    have charge : y.deal.budget + credit P.X W K P.H (P.ignition T.m) ≤
        price W.δ (P.claim y) + (bill W K P.H 1 - E.fee W.δ) := by
      apply le_trans (hl.worth h.temp ne le)
      apply price_depth h.nonneg (uses_claim hy) hy.uses cap read
      exact fun _ hc hw => ⟨hc.1,T.warm_dig_clean.mp hw⟩
    rw [fee] at charge
    linarith only [charge]
  · intro i M hm j
    rw [anchorHeat,mul_one]
    exact lit i M hm j

public lemma front [PackingAPI] (h : P.Open) : P.Front := by
  intro w j I I' f f' hj he hc hc' t ht
  obtain ⟨s,hs,hst⟩ := leave_space ht
  obtain ⟨u,v,rfl,hd,hu,hv⟩ := split_two hs
  obtain ⟨x,hx,wx,hit⟩ := build_main h hc u hu
  let T := hc'.toCrew.rail h
  obtain ⟨a,b,hl,wa,wb⟩ := T.layer h.source hv hc'.reps
  let y : Burst W K := ⟨T.ignition W a (P.ignition j), T.clean W 1 a b⟩
  obtain ⟨hy,profit,lit⟩ := cold_profit h hl he
  have both := (combine (y := y) h hx hit hy profit hd).shift j
  obtain ⟨d,z,hd',uz,wz,hz,peel⟩ :=
    hc'.wick h hst (hl.toInput.mono Set.subset_union_right) wa wb
  let result : Burst W K :=
    ⟨(x+y).deal + d, (W.p : Ω → 𝓞 K)^j * x.out + z⟩
  have peeled : ((x+y).shift j).Peel result (u∪v) t P.H (j+1) (P.pad j f') := by
    refine ⟨⟨d,rfl,hd'⟩,?_,?_⟩
    · have hut := Set.Subset.trans Set.subset_union_left hst.st
      exact (uses_shift (hx.good.uses.mono hut) _).map₂ uz (· + ·)
    · rintro M ⟨-,hp⟩
      rw [Burst.dig, Burst.dig, ← map_sub]
      dsimp only [result, Burst.shift]
      rw [Burst.out_add,mul_add,add_sub_add_left_eq_sub]
      exact peel M hp 1
  refine ⟨result, ?_, ?_, ?_⟩
  · unfold recovery
    rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact peeled.polar both
  · have fw : Fits z (P.k * W.L + P.width P.k w) :=
      wz.mono ((h.width hj.le hc.nonneg).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) W.L_pos.le)))
    exact ((fits_shift wx hj.le).add fw).mono (add_le_add le_rfl h.pad_one)
  · rintro i M ⟨⟨hx,hy⟩,hd⟩
    exact ear_add (h.ready.shift (hit i M hx) j) (hz i M hd (lit i M hy))

end Farm
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
