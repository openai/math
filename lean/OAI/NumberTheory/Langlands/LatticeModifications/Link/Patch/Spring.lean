module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bite
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
public import OAI.NumberTheory.Langlands.LatticeModifications.SweepBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.TubeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Snack
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip.RadialTube

/-!
# Spring lower bound for contact payment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

open Anchor Filter _root_.Topology Wall Capsule

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} [Serre.Available.{0}]

/-- A pressure increment lower bound, directly on anything giving coverage,
for the scan over fixed offset plaque within any station around this patch.
E.g., apply to the envelope, when formed. -/
def Spray (L : Patch l) (f : Fleet R p)
    (d δ x y ε t₀ : ℝ) (Ω : Plaque S) : Prop :=
  ∀ {I s} {U : UFrame I} [U.CI] {r : Station I l s} {A} (T : f.Round I)
    (_ : r.Valid U A) (_ : L.Around d δ r A) (h : T.Valid r U A)
    (v : Viewport U) (_ : ∀ i, v.width i = 1),
  ∀ t, t₀ ≤ t →
  ∀ a, ((T.cap r A).book h v).book.surface.Covers a
    (r.inlet A v (r.Home U A) L.base L.arm L.w t Ω) (fun _ => y*t) →
  r.s0.sigma A * area Ω * t * (∫ z in x..y, (L.volume z - ε)) ≤ clip a ⊥ ((y-x)*t)

/-- Through patch aperture, pressure payment lower bound, with a loss
arbitrarily small (times length of interval, depth, σ and area of offset plaque)
as the plaque shrinks. -/
def Spring (L : Patch l) (f : Fleet R p) : Prop :=
  ∀ d > 0, ∀ x y, 0 ≤ x → x < y → y ≤ L.aperture →
    ∀ ε > 0, ∀ t₀ > 0,
      ∀ᶠ Ω in Mask.tiny, ∀ᶠ δ in 𝓝[>] 0, L.Spray f d δ x y ε t₀ Ω

variable {L : Patch l} {f : Fleet R p} {Ω : Plaque S}
  {d δ x y z ε t₀ : ℝ}

omit [GenericKit] [Serre.Available] in
private lemma spray_vol (L : Patch l) : Continuous L.volume := by
  unfold volume ClockData.contact ClockData.contactRed
  fun_prop

private lemma spray_add (ht₀ : 0 < t₀) (xy : x < y) (yz : y < z)
    (left : L.Spray f d δ x y ε t₀ Ω) (right : L.Spray f d δ y z ε t₀ Ω) :
    L.Spray f d δ x z ε t₀ Ω := by
  intro I s U _ r A T hr ha h v hv t ht a cover
  have ht' := (ht₀.trans_le ht).le
  have l := mul_nonneg (sub_nonneg.mpr xy.le) ht'
  have r' := mul_nonneg (sub_nonneg.mpr yz.le) ht'
  have cover' := OrderSheet.covers_lower cover r'
  rw [show z*t - (z-y)*t = y*t by ring] at cover'
  have pay := add_le_add (left T hr ha h v hv t ht _ cover')
    (right T hr ha h v hv t ht _ cover)
  have c : Continuous fun z => L.volume z - ε := (spray_vol L).sub continuous_const
  rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable x y) (c.intervalIntegrable y z)] at pay
  refine pay.trans (le_of_eq ?_)
  unfold clip
  rw [show (z-x)*t = (y-x)*t + (z-y)*t by ring, lower_add l r']
  abel

omit [GenericKit] [Serre.Available] in
private lemma spray_mono {δ' : ℝ} (fit : L.Fit) (le : δ ≤ δ')
    {I s} {r : Station I l s} {A} (h : L.Around d δ r A) :
    L.Around d δ' r A := by
  refine { h with stock := ?_ }
  obtain ⟨c,sub,u,col,b⟩ := h.stock
  exact ⟨c,sub,u,fun i hi => (col i hi).trans le, fun i hi =>
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl le)
      (fit.nonneg i hi)).trans (b i hi)⟩

variable [MatchAPI] [BeaconAPI.{0}] (box : Scene.BoxChordAPI)
  (cy : f.Cyclones.{0} l) (fit : L.Fit)

include box cy fit in
/-- One secant extraction. `m` is available already at its left endpoint. -/
private lemma spray_one
    (ht₀ : 0 < t₀) (xy : x < y) {m : ℝ}
    (avg : (∫ z in x..y, (L.volume z - ε)) ≤ (y-x)*m)
    (input : m ≤ 0 ∨ ∃ e t b n δ', m = L.volume x - e ∧
      t ∈ Set.Ioo 0 t₀ ∧ 0 < b ∧ δ ≤ δ' ∧ L.Nibble f d δ' x e Ω t b n) :
    L.Spray f d δ x y ε t₀ Ω := by
  intro I s U _ r A T hr ha h v hv t ht a cover
  have tp := ht₀.trans_le ht
  have c := mul_pos (sub_pos.mpr xy) tp
  have nn : 0 ≤ r.s0.sigma A * area Ω :=
    mul_nonneg (by positivity) MeasureTheory.measureReal_nonneg
  apply le_trans (mul_le_mul_of_nonneg_left avg (mul_nonneg nn tp.le))
  rw [show _ * t * ((y-x)*m) = (r.s0.sigma A * area Ω * m) * ((y-x)*t) by ring]
  rcases input with low | ⟨e,u,b,n,δ',rfl,hu,hb,le,w⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos nn low)
      c.le).trans (clip_nonneg ..)

  have mem : L.base ∈ L.slots := by simp [slots]
  have hx : L.base ∈ A.slots := ha.slots.symm ▸ mem
  have native : S.clock.Native p ((s L.base).order false) L.w := by
    rw [ha.shape _ mem]; exact fit.span.native
  have o : (s L.base).Ordinary := by rw [ha.shape _ mem]; exact fit.ordinary
  have tip : Tip (T.cap r A) h v ⟨L.base,hx⟩ L.w :=
    (hasSpike box ⟨1,one_pos,.of_forall fun i => (hv i).ge⟩
      ((hr.legal _ hx).neutral false) o native).tip (cy U T.D T.has r A hr ⊤)

  have cover' := OrderSheet.covers_lower cover c.le
  rw [show y*t - (y-x)*t = x*t by ring] at cover'
  have core := tip.focus fit.ne native hu.1 (hu.2.trans_le ht) cover'
  have pay := w.direct_clip T hr (spray_mono fit le ha) h v hv
    (core.subdomain (Station.inlet_mono (r.berth_subset_home ..) .rfl))
  exact (le_div_iff₀ c).mp ((mul_le_mul_iff_right₀ hb).mp
    (pay.trans (TailLE_of_lower a ⊥ c b hb)))

omit [GenericKit] [Serre.Available] [MatchAPI] [BeaconAPI] in
private lemma chain {x y d : ℝ} (xy : x < y) (hd : 0 < d) {P : ℝ → ℝ → Prop}
    (trans : ∀ {x y z}, x < y → y < z → P x y → P y z → P x z)
    (one : ∀ {a b}, x ≤ a → a < b → b ≤ y → b-a < d → P a b) :
    P x y := by
  suffices h : ∀ (n : ℕ) (z : ℝ), x < z → z ≤ y → z-x < n*d → P x z by
    obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/d)
    exact h n _ xy le_rfl ((div_lt_iff₀ hd).mp hn)
  intro n
  induction n with
  | zero => intro; push_cast; intros; exfalso; linarith
  | succ n ih =>
    intro z xz zy h
    rcases lt_or_ge (z-x) d with short | long
    · exact one le_rfl xz zy short
    push_cast at h
    obtain ⟨u,au,ub⟩ := exists_between (lt_min (show z-d < z by linarith)
      (show z-d < n*d+x by linarith))
    obtain ⟨uz,h⟩ := lt_min_iff.mp ub
    have xu : x < u := by linarith
    exact trans xu uz (ih _ xu (uz.le.trans zy) (by linarith))
      (one xu.le uz zy (by linarith))

include box cy fit in
theorem spring (bite : L.Bite f) : L.Spring f := by
  intro d hd x y hx xy hy ε he t₀ ht
  obtain ⟨g,hg,osc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := x) (b := y)).uniformContinuousOn_of_continuous
      (spray_vol L).continuousOn) _ (half_pos he)
  apply chain (P := fun x y => ∀ᶠ Ω in Mask.tiny, ∀ᶠ δ in 𝓝[>] 0,
    L.Spray f d δ x y ε t₀ Ω) xy hg
  · intro _ _ _ xy yz a b
    filter_upwards [a,b] with _ a b
    filter_upwards [a,b] with _ a b using spray_add ht xy yz a b
  intro a b xa ab by' short
  let m := L.volume a - ε/2
  have avg : (∫ z in a..b, (L.volume z - ε)) ≤ (b-a)*m := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine intervalIntegral.integral_mono_on ab.le
      (((spray_vol L).sub continuous_const).intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) ?_
    rintro z ⟨az,zb⟩
    have close : dist z a < g := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr az)]
      exact (sub_le_sub zb le_rfl).trans_lt short
    have h := osc z ⟨xa.trans az, zb.trans by'⟩ a ⟨xa, ab.le.trans by'⟩ close
    rw [Real.dist_eq, abs_lt] at h
    unfold m
    linarith
  rcases (hx.trans xa).eq_or_lt with e | ha
  · have low : m ≤ 0 := by
      unfold m
      simp [← e, volume, ClockData.contact, fit.panels.ne', (half_pos he).le]
    exact .of_forall fun _ => .of_forall fun _ =>
      spray_one box cy fit ht ab avg (.inl low)
  filter_upwards [bite d hd a ⟨ha,ab.trans_le (by'.trans hy)⟩
    _ (half_pos he) _ (half_pos ht)] with Ω nb
  obtain ⟨δ',pos,t,p,b,hb,n,w⟩ := nb
  filter_upwards [Ioc_mem_nhdsGT pos] with _ le using spray_one box cy fit ht ab avg
    (.inr ⟨_,_,_,_,_,rfl,⟨p.1,p.2.trans_lt (half_lt_self ht)⟩,hb,le.2,w⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
