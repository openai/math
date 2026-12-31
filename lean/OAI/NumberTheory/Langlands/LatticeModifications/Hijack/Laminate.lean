module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Laser
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.FieldTrip.Greetings
import OAI.NumberTheory.Langlands.LatticeModifications.Laminate
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Dual coatings for hijack geometry

Inner glaze: bounded thickness; outer glaze: many layers.
We are close through the short temperature, so gaze through the inner
glaze for the valuation tests. The outer glaze supplies a well
for the pricing bracket.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack

open Analysis.Langlands
open Digit Real Fr Traj Rates Filter FieldSetup FieldSetup.Scope Matrix
set_option autoImplicit false

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {q : l.Quake} {s : Bool} {X : q.Loupe (fun _ => s)}

lemma nest {ι : Type} [Fintype ι] [DecidableEq ι]
    {b : ℝ → (FrameC p)ˣ} {n} (hb : Lacquer b n)
    (x : ℝ → Fr p ι) (a : ℝ → (FrameC p)ˣ) (d : ℝ) :
    SubTo d (lo (a*b) x) (lo a x) ∧ SubTo d (hi a x) (hi (a*b) x) := by
  constructor
  · have e : lo (a*b) x = lo b (lo a x) := by
      rw [mul_comm]
      funext u
      rw [lo, Pi.mul_apply, map_mul, mul_assoc]
      rfl
    rw [e]
    exact (hb.padded _).low
  · have e : hi (a*b) x = hi b (hi a x) := by
      rw [hi, _root_.mul_inv_rev]
      funext u
      rw [lo, Pi.mul_apply, map_mul, mul_assoc]
      rfl
    rw [e]
    exact (hb.padded _).high

open FieldTrip


lemma cast [ShellBaseAPI] [HaveBridge] [HaveKinematics]
    (solo : Solo l) (ahead : q.Ahead) {D g : ℝ} (hg : 0 < g)
    {m : Micro} {u} (f : FieldTrip X D g m u)
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hn' : 4 * exp (1+D) ≤ (p : ℝ)^n * g)
    (hN' : m.M^300 * exp (1+D) ≤ (p : ℝ)^N * g)
    (hl : exp (m.lg ^ 2) * (p : ℝ)^(1 + thickness S n + thickness S N) ≤ m.coarse)
    {B : ℝ} (hB : ((1 + thickness S n : ℕ) : ℝ) *
      Fintype.card (S.Idx f.leg) * logP p ≤ B) :
    ∃ P : Plot (f.signal X.center) f.band B m u, ∀ {t c d x},
      Case f t c d x → P.Hit t c (d f.i) (f.signal x) := by
  let v := fun z => Coil.ft p (f.band.shift p z) (q.tag f.i.1).z
  have hv : Lacquer v 1 :=
    ⟨(f.band.step_shift p).map (fun k => Coil.ft p k _),
      fun _ _ => (Shellac.tag _).twist _⟩
  let a := v * f.coating n
  have ha : Lacquer a _ := hv.mul (f.coat n)
  have hb := f.coat N
  have hw := ha.mul hb

  let y := (f.signal X.center).M
  have sane (x : q.Pair) : (f.signal x).Sane :=
    l.kinematics.sane (x.site s).realized
      (l.kinematics.sorted (subset_closure f.ord) none).toReady _ _
  have sy := sane X.center
  let L := Rates.span m u
  have Lpos : 0 < L := mul_pos f.pos (by positivity)
  obtain ⟨E,he,hbr,hlo,hhi,_⟩ := hw.env sy f.shelf hl L
  obtain ⟨spot⟩ := laser f ahead hg
  have pady := hw.padded (d := L) y
  have padi := ha.padded (d := L) y
  obtain ⟨nest₁, nest₂⟩ := nest hb y a L
  have rate := E.rate_eq (T := f.signal X.center) he
  rw [sy.mean, zero_add] at rate
  have narrow : E.base - Fr.rate E.g (hi a y) ≤ B := by
    rw [← rate, ShellBaseAPI.rate, ShellBaseAPI.rate, ha.hi_height sy.step]
    linarith only [hB]
  let P : Plot (f.signal X.center) f.band B m u :=
    ⟨E,_,_,hi a y,spot.beam,Lpos,f.op,f.short,hbr,hlo,hhi,
      ⟨sy.step,he,pady.low,pady.high⟩, rate, ha.hi_step sy.step,padi.high,nest₂,narrow,
      spot.step, by
        intro v hv hon
        obtain ⟨hs,hc⟩ := spot.spot hon
        have hs' := hs.set (d := L * exp (-v)) (((f.coat n).ok v hv).whole _)
        exact ⟨⟨hs'.fit, hs'.pivot, hs'.axis, hs'.ne, hs'.top,
          (nest₁ _ hv).trans hs'.bot⟩,hc⟩⟩
  refine ⟨P, ?_⟩
  intro t c d x h
  obtain ⟨e,pad⟩ := cover ahead hg h hN (by positivity) hN'
  obtain ⟨_,small⟩ := cover ahead hg h hn (by norm_num) hn'
  have pw := (ha.padded _).trans pad
  have ps := (hv.padded _).trans small
  exact ⟨⟨(sane x).step,he.trans e,pw.low,pw.high⟩,FieldTrip.close solo ahead h e,
    ps.high.mono h.range, fun _ hon => spot.turn hon h,
    h.reach,h.fit,(f.zpos hg _).le.trans (h.zle _)⟩

def layers (m : Micro) := ⌈m.lg ^ 2⌉₊

public theorem fieldAPI [ShellBaseAPI] [HaveBridge] [HaveKinematics]
    (solo : Solo l) (ahead : ∀ q : l.Quake, q.Ahead) : FieldAPI l where
  good D g hg := by
    have hp : 1 < (p : ℝ) := Nat.one_lt_cast.mpr p.property.one_lt
    obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const' hg).eventually
        (eventually_ge_atTop (4 * exp (1+D))))).exists
    let b := fun i => ((1 + thickness S n : ℕ) : ℝ) * Fintype.card (S.Idx i) * logP p
    obtain ⟨B,hB⟩ := (Set.finite_range b).bddAbove
    refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right ..), ?_⟩
    apply Growth.eventually
    intro U hu
    have hm : BigMicro U (fun m => m) := tendsto_iff_comap.mpr hu
    have h : ∀ᶠ m in U.f,
        m.M^300 * exp (1+D) ≤ (p : ℝ)^layers m * g ∧
        exp (m.lg ^ 2) * (p : ℝ)^(1 + thickness S n + thickness S (layers m)) ≤ m.coarse := by
      apply Eventually.and
      · growth unfold [layers] [hm.scale,hp,hg]
      · growth unfold [layers, thickness, Micro.coarse, Micro.bandwidth] [hm.scale,hp]
    filter_upwards [h] with m hm'
    intro q s X u f
    exact cast solo (ahead q) hg f hn (by unfold layers; positivity) hn' hm'.1 hm'.2
      ((hB (Set.mem_range_self f.leg)).trans (le_max_left ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
