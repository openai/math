module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act.Voice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReversePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.Efficiency
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ride
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Light
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tariff
import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Clearing
import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Heard
import OAI.NumberTheory.Langlands.GaloisReciprocity.Twin
import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act.Mute
import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act.Stereo
import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Optimizer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Greedy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseCross
import OAI.NumberTheory.Langlands.GaloisReciprocity.Checkpoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalSlope
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalSpecVisible
import OAI.NumberTheory.Langlands.Radial

/-!
# Efficient crossings and lower-channel loudness; final tour (saturation)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip

open FundamentalCurve
open ArithmeticIntersections Packet Fwd Filter
open scoped _root_.Topology Ac
variable {L : ℝ} {t : Terrain} {f : Fixture L} {v : Venue f} {D : Desk t}


/-- The stable-cut efficiency estimate from the primal tape, flipped over. -/
public class Boost : Prop where
  bound (b : Base) [b.Valid] {L : ℝ} {T : ETape b.P L}
    (h : T.Valid) {t : Terrain} {x : Glyph t T} (hx : x.Stable .full)
    {X Y : t.Frame L} {p j} {a c} (hop : Cross p j X.val Y.val a c)
    {z} (hn : 0 ≤ z) (le : c - a ≤ Y.val.lowerDepth p z) (w) :
    gap ⊤ ((T.cross p X Y w a c).pull (b.P.sp p a c _ (x X w))) ≤
      z * X.val.band.upper * gap ⊤ (x X w)

namespace Act
variable (s : Act v D) {i : Probe.Index} {a : Mat}

abbrev age (s : Act v D) := s.X.val.age
abbrev thin (i : Probe.Index) := (s.Y i).val.age

def z (i : Probe.Index) (p : Nat.Primes) :=
  s.thin i * logPrime p + (s.age - s.thin i) * weightP p

def slack (i : Probe.Index) :=
  Real.exp (s.Y i).val.band.len *
    (s.age / (s.age - s.thin i) +
      (s.age / s.thin i * s.X.val.band.upper) / Probe.scale i)

lemma z_calc (h : s.Live i) (p) :
    0 ≤ s.z i p ∧ s.depth i p - 0 ≤ (s.Y i).val.lowerDepth p (s.z i p) := by
  have k := mul_pos (sub_pos.mpr h.age) (weightP_pos p)
  refine ⟨add_nonneg (mul_pos (s.Y i).val.pos (logPrime_pos p)).le k.le, ?_⟩
  have lo : (s.Y i).val.band.lower = Probe.scale i := s.fast.lower_high i
  rw [sub_zero, Box.lowerDepth,z,add_sub_cancel_left,max_eq_left k.le,lo]
  change (s.age - s.thin i) * _ * _ ≤ _
  exact le_of_eq (by ring)

lemma z_price (h : s.Live i) (p) (hp : p ∈ s.samples i) :
    s.z i p * (s.mid i p).val.band.upper * (s.mid i p).val.mass ≤
      s.scale i p * s.slack i := by
  have ms : (s.mid i p).val.mass = s.age * (s.Y i).val.band.len := by
    simp [Box.mass,mid,shifted,age]
  have lo : (s.Y i).val.band.lower = Probe.scale i := s.fast.lower_high i
  have lmid : (s.mid i p).val.band.lower = Probe.scale i * Real.exp (-logPrime p) := by
    rw [← lo]
    simp [mid,shifted,FBand.lower,Real.exp_add]
  have up : (s.mid i p).val.band.upper =
      Real.exp (s.Y i).val.band.len * (Probe.scale i * Real.exp (-logPrime p)) := by
    rw [← lmid]
    have len : (s.Y i).val.band.len = (s.mid i p).val.band.len := by simp [mid,shifted]
    rw [len, FBand.lower, ← Real.exp_add, FBand.len, sub_add_cancel]
    rfl
  have ratio : Real.exp (-logPrime p) ≤ s.X.val.band.upper / Probe.scale i := by
    rw [le_div_iff₀' (Probe.scale_pos i), ← lmid]
    exact Real.exp_le_exp.mpr ((sub_pos.mp (s.mid i p).val.band.len_pos).le.trans
      (s.mid_le hp).1.2)
  rw [z, up, ms, slack, mul_div_assoc]
  have d : 0 < s.age - s.thin i := sub_pos.mpr h.age
  have k : 0 < s.thin i := (s.Y i).val.pos
  have g := mul_le_mul_of_nonneg_left ratio (div_pos s.X.val.pos k).le
  have r : 0 ≤ s.scale i p := (mul_pos (h.pos p) (s.Y i).val.mass_pos).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right g _) (Real.exp_pos _).le) r)
  rw [scale,Box.mass]
  change _ ≤ ((s.age - s.thin i) * Probe.scale i * weightP p *
    (s.thin i * (s.Y i).val.band.len)) * (_ * (_ + s.age / s.thin i * _))
  rw [weightP_eq]
  apply le_of_eq
  field_simp

lemma slack_lim : Tendsto s.slack s.q.flt (𝓝 1) := by
  have len : Tendsto (fun i => (s.Y i).val.band.len) s.q.flt (𝓝 0) := by
    refine (s.fast.narrow.comp s.q.fst_outer).congr (fun i => ?_)
    change _ = (s.q.high i).band.len
    simp [Probe.high]
  have age : Tendsto s.thin s.q.flt (𝓝 0) := s.fast.age
  have pa : 0 < s.age := s.X.val.pos
  have small : Tendsto (fun i => (s.age / s.thin i * s.X.val.band.upper) / Probe.scale i)
      s.q.flt (𝓝 0) := by
    refine Probe.tendsto_inner tendsto_const_nhds (Eventually.of_forall fun k => ?_)
    have lo : Tendsto (fun n => Probe.scale (k,n)) s.q.innerU atTop :=
      (Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop).mono_left s.fast.large
    exact (tendsto_const_nhds (x := s.age / (s.q.ref k).age * s.X.val.band.upper)).div_atTop lo
  unfold slack
  simpa [pa.ne'] using (Real.continuous_exp.continuousAt.tendsto.comp len).mul (((tendsto_const_nhds (x := s.age)).div
    (age.const_sub s.age) (by simpa using pa.ne')).add small)

lemma floor_cost [Boost] (h : s.Live i) (x : D.F.pred a)
    (va : (s.b.T.array a).Valid) (p) (hp : p ∈ s.samples i) :
    gap ⊤ (s.floor x i p) ≤ s.scale i p * (s.slack i * gap ⊤ x) := by
  let T := s.b.T.array a
  let m := s.mid i p
  have th := tone s.b x
  have up :
      (T.resG s.X m s.w).push (s.b.showAt.glyph x m s.w) ≤ s.b.showAt.glyph x s.X s.w :=
    Mor.push_le_iff.mpr (th.1.restrict trivial trivial (s.mid_le hp)).ge
  have le :
      s.b.wave m s.w p 0 (s.depth i p) x ≤
      (T.resR p s.X m s.w 0 (s.depth i p)).pull (s.b.wave s.X s.w p 0 (s.depth i p) x) :=
    Mor.push_le_iff.mp (va.places.push_sp_le trivial 0 _ (T.res s.X m s.w) up)
  have g : gap ⊤ (s.b.showAt.glyph x m s.w) = gap ⊤ x * m.val.mass := by
    have e : rk (⊤ : ((s.b.T.array a).S m s.w).Cut) =
        rk (⊤ : D.F.pred a) * m.val.mass := by
      have r : s.b.showAt.glyph (⊤ : D.F.pred a) m s.w = ⊤ :=
        (s.b.showAt.generic m s.w).app_top
      rw [← r, (tone s.b _).2.2]
    rw [gap,top_inf_eq,gap,top_inf_eq,th.2.2,e,sub_mul]
  obtain ⟨nz,b⟩ := s.z_calc h p
  have cost := Boost.bound v.B va th.1.stable (h.cross hp) nz b s.w
  rw [g, mul_comm (gap _ _), ← mul_assoc] at cost
  erw [floor,mic,Mor.seq_pull, ← mul_assoc]
  refine le_trans ?_ (cost.trans
    (mul_le_mul_of_nonneg_right (s.z_price h p hp) (gap_nonneg ..)))
  exact gap_anti_right ((T.cross p m (s.Y i) s.w 0 (s.depth i p)).pull_mono le) _

public theorem loud [FitKit] [Boost] [ConcertAPI] [ETape.SlotValidAPI]
    (theory : s.q.Theory v.B.P t.good) : s.Loud := by
  intro a x
  rcases (FitKit.array v.B s.b.T s.b.valid a).cases with h|h
  · obtain ⟨r,c,b⟩ := meter_le s.b s.fast h theory (lt_dial s.X) x ⊤
    have upper : Tendsto (s.volume (s.floor x)) s.q.flt (𝓝 r) :=
      c.congr' (s.live.mono fun i hi => by
        rw [s.meter_eq hi h]
        have e : (fun j => s.floor x j ⊓ s.roof (⊤ : D.F.pred a) j) = s.floor x := by
          funext j; rw [s.roof_top, inf_top_eq]
        rw [e])
    let y : D.F.pred a := ⊤
    have bound := le_of_tendsto_of_tendsto
      ((s.roof_volume y).sub upper)
      (s.gain_lim.mul (s.slack_lim.mul_const (gap ⊤ x))) (s.live.mono fun i hi => by
        change s.volume _ i - s.volume _ i ≤ s.gain i * _
        rw [volume,volume, ← s.sub,gain, ← s.mul]
        refine s.mono i (fun p hp => ?_)
        rw [show y = _ from rfl,s.roof_top]
        simpa only [gap,top_inf_eq] using! s.floor_cost hi x h p hp)
    have e : r = rk x * s.μ := by
      unfold y at bound
      rw [one_mul,gap,top_inf_eq] at bound
      refine le_antisymm b ?_
      linear_combination bound
    exact e ▸ upper
  · have e : s.floor x = s.roof x := by
      funext i p
      exact (h.slotR p 0 (s.depth i p) (s.Y i) s.w).onlyCut
    rw [e]
    exact s.roof_volume x

end Act

open Arith

public theorem Boost.proof [Arith.ReversalAPI] [HaveReversePlaces] [ETape.ReversalAPI]
    [HaveTiltTrick] [Fuse.EfficiencyAPI] : Boost where
  bound b _ _ T h _t x hx X Y p j a c hop z hn le w := by
    obtain ⟨S,⟨r⟩⟩ := Arith.exists_reversal b.R
    have := r.full
    have := r.ambient
    obtain ⟨Q,hr,hq⟩ := b.P.exists_reverse r
    have vq := hq h.places
    let U := T.rev r Q
    have valid : U.Valid := (ETape.ReversalAPI.turns h vq hr).valid
    have good := Fuse.EfficiencyAPI.fixed valid
    have fixed : U.Fixed X w (r.cut (x X w)) := by
      intro p q _ _ v le
      subst U
      rw [T.rev_radSG,T.rev_radSG, ← r.cut_pull, ← r.cut_pull]
      exact congrArg r.cut (((hx.flow h.fit p X).pull le).trans ((hx.flow h.fit q X).pull le).symm)
    have hop' : Cross p j X.val Y.val (-c) (-a) :=
      ETape.reflect_cross (neg_add_cancel _) (neg_add_cancel _) hop
    have cost := (good.bound trivial hop' hn (by simpa [sub_eq_add_neg,add_comm] using le)).len w fixed
      (good.bot X w)

    have ad := add_neg_cancel a
    have cb := add_neg_cancel c
    have := h.places.spec (p := p) trivial
    have := vq.spec (p := p) trivial
    let low (u : (T.S X w).Cut) := (T.cross p X Y w a c).pull (b.P.sp p a c _ u)
    have flip (u : (T.S X w).Cut) :
        U.crossed p X Y w (-c) (-a) (r.cut u) =
          (hr p).windowCut ad cb _ (low u) := by
      have sw := (hr p).windowCut_sp_visible (b.P.spec p) (Q.spec p) ad cb
        ((T.S X w).visible_of_dense u)
      subst U
      rw [Tape.crossed,h.reverse_cross (hr p) ad cb hop']
      exact (congrArg _ sw.symm).trans ((hr p).windowMap_push ..)
    rw [len_rk vq,len_rk vq,← gap,← r.cut_top,flip,flip,
      (hr p).gap_windowCut,r.gap_cut] at cost
    have top : low ⊤ = ⊤ := by
      unfold low
      rw [h.places.sp_top trivial,Mor.pull_top]
    rwa [top] at cost

public theorem tour [Heating] [AcousticAPI] [Boost]
    [ETape.SlotRichAPI] [ETape.RankAPI] [ETape.DepthAPI] [RideAPI]
    (le : t.L ≤ L) (hor : Horizon t.good) {s : League f t}
    (air : s.OnAir) (reg : s.campus.Regular) (D : s.campus.Kiosk) :
    ∃ (E : s.campus.Kiosk) (u : D.Push E), E.Saturated ∧ Campus.Saves D E u := by
  refine saturation air (TwinLights.proved hor) ?_ (air.hasGreedy reg) D
  refine refrain (chorus s fun p => ?_) (clearing s le) heard
  obtain ⟨q, -, v⟩ := ConcertAPI.exists_probe t le (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  have := Heating.excess p.v.B
  have theory := v.toValid.theory hor (p.b.valid.places.mono (Set.subset_univ _))
  refine ⟨q,v,theory,fun X => ?_⟩
  let a := (⟨p.b,X,q,v,hor⟩ : Act _ _)
  exact a.session ⟨a.loud theory,a.quiet_channels⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
