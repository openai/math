module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet.Sheltered
public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Coupons
import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Pitch

/-!
# Lower slopes at absolute depths

Place one coupon into the tray of arrays. The gap estimate
on coupon expenditure persists in the pressure derivative.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth

open Filter PressureRoots
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}
    [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
    [Serre.Available.{0}] {Ω : Type} [MeasurableSpace Ω]
    (g : Booth r U A f Ω) {c d : Bouquet.Price r A}

attribute [local instance] prob

include g in
lemma sigma_limit :
    Tendsto (fun i => (r.s i).sigma A) U.f (𝓝 (r.s0.sigma A)) := by
  refine ((tendsto_finsetSum A g.rv.s.score).neg.rexp).div ?_ (r.s0.vol_pos A).ne'
  unfold Schedule.vol
  apply tendsto_finsetProd
  intro k hk
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hk
  have cont : Continuous S.clock.vol := by unfold ClockData.vol; fun_prop
  exact (cont.tendsto _).comp (g.rv.s.reference b hb)

variable {u L : ℝ}

private lemma arrays_funding (hb : b.Sheltered U A g.bank) (hu : 0 < u)
    {s : ∀ i, Finset (r.poses A i)} (hs : ∀ᶠ i in U.f, Funding f b u L (s i)) :
    s ∈ g.arrays := by
  apply g.relay.arrays.ge
  obtain ⟨n,tier⟩ := hb u hu
  obtain ⟨M,hM⟩ := exists_gt (L*r.s0.sigma A)
  refine ⟨n,M,?_⟩
  filter_upwards [hs,tier,(g.sigma_limit.const_mul L).eventually (ge_mem_nhds hM)]
    with i hs tier hM
  refine ⟨fun x hx => tier x (b.domain_unpin _ _ _ _ (hs.where_ x hx)),?_⟩
  have cost := hs.cost
  rw [Station.quota_eq, scale, mul_comm _ ((r.s i).sigma A), ← mul_assoc L] at cost
  exact cost.trans (mul_le_mul_of_nonneg_right hM (Reserve.unit_pos ..).le)

private lemma cost_pack {s : g.arrays} {i h} (p : Bouquet.Price r A)
    (hp : ∀ x ∈ s.val i, p ⟨i,x⟩ = h) (e) :
    (g.cap e).cost g.v p s.val i =
      rk (pack (g.seat (e i)) (s.val i) (g.v.W i) h)/g.prog.unit i := by
  unfold Capsule.cost pack
  rw [g.width, one_mul]
  refine congrArg (fun x => rk x / g.prog.unit i) (Finset.sup_congr rfl ?_)
  intro x hx
  rw [hp x hx, Capsule.item, g.width, one_mul]
  rfl

variable [U.CI]
private lemma curve_lower (hb : b.Sheltered U A g.bank) (hu : 0 < u) (pin : Bool)
    {h h' G : ℝ} (hh : h < h')
    (hy : ∀ᶠ i in U.f, ∃ s : Finset (r.poses A i), Funding f b u L s ∧
      ∀ e : f.Single, ∀ w ≥ h', G * scale f r A i ≤ gap (pack e s w h') (pack e s w h)) :
    G * (r.s0.sigma A) ≤ (b.ray A).curve g.P u pin h' - (b.ray A).curve g.P u pin h := by
  let p := (b.ray A).offer u pin h'
  have hp : Cheap U p := Desk.cheap_offer
  have hw := sub_nonneg.mpr hh.le
  have cap := g.desk.curve_cap (b := b.ray A) u pin h' hw
  rw [sub_sub_cancel] at cap
  rw [cap]
  obtain ⟨s,hs⟩ := U.eventually_exists.mp hy
  let a : g.arrays := ⟨s,g.arrays_funding hb hu (hs.mono (fun _ hi => hi.1))⟩
  refine le_trans ((g.desk.test_change hp hw a).lower g.read ?_) (g.desk.meter_le hp hw a)
  intro e
  rw [g.desk.clip_take hp a hw]
  refine le_of_tendsto_of_tendsto (g.sigma_limit.const_mul G)
    ((g.tendsto hp a e).sub (g.tendsto (hp.sub _) a e)) ?_
  filter_upwards [hs,g.wide h'] with i hs wi
  have val (x) (hx : x ∈ a.val i) : p ⟨i,x⟩ = h' :=
    Set.indicator_of_mem (by exact b.domain_pin _ _ _ _ (hs.1.where_ x hx)) _
  rw [g.cost_pack (s := a) p val e,
    g.cost_pack (s := a) (fun x => p x - (h'-h))
      (h := h) (fun x hx => by rw [val x hx, sub_sub_cancel]) e,
    ← sub_div, le_div_iff₀ (show 0 < g.prog.unit i from Reserve.unit_pos ..),
    ← pack_gap _ _ wi hh.le, mul_assoc, mul_comm _ (g.prog.unit i)]
  exact hs.2 _ _ wi

lemma initial {J} (h : Coupons f b U A J) :
    b.Sheltered U A g.bank → (b.ray A).Initial g.P J := by
  intro hb t ht pin j hj hj'
  by_contra! lt
  obtain ⟨a,⟨ha,aj⟩,alt⟩ := Ray.exists_smaller hj lt
  obtain ⟨l,al,lj⟩ := exists_between aj
  have tend : Tendsto (fun ν => ν * b.simplex A a) (𝓝[<] 1) (𝓝 (b.simplex A a)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ))
      (show Tendsto id (𝓝 1) (𝓝 (1:ℝ)) from tendsto_id)).mul_const (b.simplex A a)
  apply alt.not_ge
  apply le_of_tendsto tend
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with ν hv
  obtain ⟨L,h⟩ := h ht ha al lj hj' ν hv
  have pos := mul_lt_mul_of_pos_left lj ht
  have s := g.curve_lower hb ht pin pos h
  refine le_trans ?_ (secant_le (g.desk.curved.convex ..) (sub_pos.mpr pos))
  rw [secant, sub_sub_cancel, le_div_iff₀ (sub_pos.mpr pos)]
  refine le_trans (le_of_eq ?_) s
  unfold Bouquet.simplex
  ring

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Booth
