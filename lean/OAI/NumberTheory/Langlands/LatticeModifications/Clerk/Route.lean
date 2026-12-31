module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Scale
import OAI.NumberTheory.Langlands.LatticeModifications.Feather

/-! Steady coupon pricing. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}
open Worth Pane Pillar
variable {x : r.F → ℝ} {j : ℝ}

namespace Patch

lemma near (P : Patch e paint x j) (v : e.Valid) :
    ∀ᶠ k in 𝓝 j, Patch e paint x k := by
  have t := (paint.continuous_of_finiteDimensional.comp
    ((continuous_const (y := x)).prodMk continuous_id)).continuousAt (x := j)
  filter_upwards [lt_mem_nhds P.pos, t.eventually (((v.wide _).mp P.wide).eventually)] with
    k p w using ⟨P.nn,p,(v.wide _).mpr w⟩

lemma cont (v : e.Valid) : Continuous (rate e paint x) :=
  v.usable.sound.gross_continuous.comp (paint.continuous_of_finiteDimensional.comp
    (continuous_const.prodMk continuous_id))

end Patch

variable [Serre.Available.{0}]
variable {T : Type*} {V : Filter T} {n : T → ℕ} {K : T → Worth.Mask S}

/-- Audience-kin route, at one normalized share. -/
structure Ride (Q : Ministry.Floor r h e) (V : Filter T) (n : T → ℕ)
    (K : T → Worth.Mask S) (a : T → Client M) (x : r.F → ℝ) (m : ℝ) : Prop where
  late : Tendsto n V atTop
  tiny : Tendsto K V (Mask.lit (mass Ω))
  kin : ∀ᶠ t in V, ∃ b, Kin Q (a t) b m
  tends : Tendsto (fun t => obs r (a t).A) V (𝓝 x)

variable [PrintingKit]

namespace Bank
variable {a : T → Client M} {m w : ℝ} {k : T → ℝ} {l : ℝ} {f : e.O.Fee}
variable (B : Bank Q paint) (R : Ride Q V n K a x m) (P : Patch e paint x j)
variable (hk : Tendsto k V (𝓝 l)) (hp : 0 < l) (hf : f ∈ e.O.costs) (hw : 0 < w)
include B R P hk hp hf hw

lemma up (lt : l < j) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in V,
      net Q (a t) (n t) (K t) (k t) f w / mass Ω (K t) ≤
        w * (m * (rate e paint x j + ε)) := by
  have v := B.basic.eagle
  have hw' := v.usable.sound.shift_mem hf w
  obtain ⟨U,u,h⟩ := B.sky P he
  filter_upwards [R.late.eventually h,R.tends.eventually u,R.kin,
    (R.late.prodMk hk).eventually (coupon_small v hp hf),
    R.late.eventually (cheap v P.pos e.O.costs.zero_mem),
    v.coupon_order R.late hk tendsto_const_nhds lt hw' e.O.costs.zero_mem,
    R.tiny.eventually Mask.lit_pos] with t sky obs ⟨b,z⟩ small c order pos
  have q := z.flies.famous
  rw [div_le_iff₀' pos,mul_left_comm _ w]
  refine (coupon_ribbon q (small _) hw).upper (coupon_ribbon q (c (K t)) one_pos)
    (q.anti (coupon_step (small _) hw.le).1 (c _) (order _)) ?_
  rw [one_mul]
  exact sky _ _ _ z.flies obs

lemma down (lt : j < l) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in V,
      w * (m * (rate e paint x j - ε)) ≤
        net Q (a t) (n t) (K t) (k t) f w / mass Ω (K t) := by
  have v := B.basic.eagle
  obtain ⟨i,g,h⟩ := exists_between lt
  obtain ⟨U,u,D,d,h'⟩ := B.low P he g
  filter_upwards [R.late.eventually h',R.tends.eventually u,R.kin,
    (R.late.prodMk hk).eventually (coupon_small v hp hf),
    R.late.eventually (cheap v (lt_trans P.pos g) e.O.costs.zero_mem),
    v.coupon_order R.late tendsto_const_nhds hk h e.O.costs.zero_mem hf,
    R.tiny.eventually Mask.lit_pos,R.tiny.eventually d]
    with t lo obs ⟨b,z⟩ small c order pos bit
  have q := z.flies.famous
  rw [le_div_iff₀' pos,mul_left_comm _ w]
  exact (coupon_ribbon q (small _) hw).lower
    ((lo _ bit _ _ _ z obs).anti (q.anti (c _) (small _) (order _)))

omit hp P in
lemma income (P : Patch e paint x l) :
    Tendsto (fun t => net Q (a t) (n t) (K t) (k t) f w / mass Ω (K t)) V
      (𝓝 (w * (m * rate e paint x l))) := by
  have near := P.near B.basic.eagle
  have t : Tendsto (fun i => w * (m * (rate e paint x i + (i-l)))) (𝓝 l)
      (𝓝 (w * (m * rate e paint x l))) := by
    have c : Continuous (rate e paint x) := Patch.cont B.basic.eagle
    simpa using (((c.tendsto l).add (tendsto_id.sub_const l)).const_mul m).const_mul w
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨i,⟨p,h⟩,g⟩ := (((near.and (t.eventually (lt_mem_nhds hr))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Iio l))).and self_mem_nhdsWithin).exists
    rw [← add_sub_assoc,← sub_sub_eq_add_sub] at h
    filter_upwards [B.down R p hk P.pos hf hw g (l-i) (sub_pos.mpr g)] with _ h' using
      h.trans_le h'
  · intro r hr
    obtain ⟨i,⟨p,h⟩,g⟩ := (((near.and (t.eventually (gt_mem_nhds hr))).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi l))).and self_mem_nhdsWithin).exists
    filter_upwards [B.up R p hk P.pos hf hw g (i-l) (sub_pos.mpr g)] with _ h' using
      h'.trans_lt h

end Bank

lemma Bank.test (B : Bank Q paint) : PriceTest r Q.D e paint Q.Z := by
  intro T V n a k j A x late tiny ap pos noble tends wide f hf w hw
  let E (t) := Classical.epsilon fun E => ∃ b, Kin Q ⟨A t,E⟩ b 1
  let g (t) : Client M := ⟨A t,E t⟩
  have ride : Ride Q V.f n a g x 1 := {
    late := late
    tiny := tiny.mono_right (Mask.lit_mono _ (Mask.bits_le Ω))
    kin := noble.mono fun _ h => Classical.epsilon_spec (B.seat h)
    tends := tends }
  have nn : 0 ≤ x := fun c => ge_of_tendsto (tendsto_pi_nhds.mp tends c)
    (noble.mono fun _ h => obs_nonneg h.buyer c)
  have lim := B.income ride ap hf.mem hw ⟨nn,pos,wide⟩
  rw [one_mul] at lim
  intro s hs
  apply (V.eventually_prod).mpr
  filter_upwards [ride.kin,(late.prodMk ap).eventually (coupon_small B.basic.eagle pos hf.mem),
    lim.eventually (eventually_eventually_nhds.mpr hs)] with t ⟨b,z⟩ c h
  have p := z.flies.gain (c (a t)) (coupon_step (c (a t)) hw.le).1
  simp only [one_mul] at p
  exact (p.div_const _).eventually h

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
theorem bankProof [Custodian.PrintingKit] : BankKit where
  price := Bank.test
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
