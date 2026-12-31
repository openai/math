module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radar

/-!
# Fission of sale certificates

For sale cut p and annual film width W,
* spoil = gap(p, basis) at width W
* spoil × radio factor = packet test error

In particular, o(1)-spoil (in units of terrain wealth) gives camera
focus on the vote passed from that FG cut itself.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open CategoryTheory.Langlands
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] {o : Outpost B}

namespace Sight

variable (z : Sight s o.sys)

def basis := z.r.plan z.w

def spoil (W : ℝ) (p : z.cut) : ℝ :=
  gap (genRed W p) (genRed W z.basis) / W

def latch (p : z.cut) := z.shot.barrel.push (z.faint (z.seal p))

lemma speak_eq (p : z.cut) : z.speak p = z.shot.toss (z.latch p) :=
  z.light_eq _

def Calibrated : Prop :=
  z.shot.barrel.ker = z.faint (z.seal z.basis)

variable {z} {W : ℝ} {f : z.Film W} (ex : f.Exposed)

include ex

lemma sealGap (p q : z.cut) :
    gap (z.seal q) (z.seal p) = gap (genRed W p) (genRed W q) / W := by
  rw [← ex.reduce, ← ex.reduce, gap_eq (genRed W p), sub_div, ← ex.price, ← ex.price,
      ex.dark, inf_comm]
  simp [gap]

variable (on : z.On) (cal : z.Calibrated)

include on cal

lemma kerGap (p : z.cut) :
    gap z.shot.barrel.ker (z.faint (z.seal p)) =
      z.spoil W p * (B.fuel S).ribbon z.w := by
  erw [cal, on.faint_gap, sealGap ex]; rfl

lemma pullGap (p : z.cut) :
    rdist (z.shot.feed.pull (z.speak p)) (z.glare (z.seal p)) =
      z.spoil W p * z.factor := by
  have le : z.glare (z.seal p) ≤ z.shot.feed.pull (z.speak p) :=
    (z.shot.feed.push_le_iff ..).mp le_rfl
  rw [rdist, gap_eq_zero.mpr le, add_zero, z.speak_eq, on.toss_gap, latch, Mor.pull_push]
  have u : ∀ a b : Sb (z.shot.load z.shot.coin), gap (a ⊔ b) a = gap b a := by
    intro a b
    rw [gap_eq, sup_eq_left.mpr le_sup_left, sup_comm, ← gap_eq]
  rw [u,kerGap ex on cal, factor,mul_assoc]

end Sight

namespace Actual

variable {I : Type} (z : Actual s o I) (U : UFrame I)

abbrev WheelCut := ∀ i, Sb ((z i).shot.eval (z i).shot.wheel)
abbrev ribbon (i : I) := (B.fuel S).ribbon (z i).w

structure Exposed (W : I → ℝ) : Prop where
  calibrated : ∀ᶠ i in U.f, (z i).Calibrated
  on : ∀ᶠ i in U.f, (z i).On
  film : ∀ᶠ i in U.f, ∃ f : (z i).Film (W i), f.Exposed
  epi : ∀ᶠ i in U.f, (z i).shot.barrel.Epic

structure Flush (pmt : I → ℝ) (v : z.WheelCut) (p : z.Cut) : Prop where
  price : ∃ r, Tendsto (fun i => gap ⊤ (v i) / pmt i) U.f (𝓝 r)
  test : Tendsto (fun i =>
      rdist ((z i).shot.barrel.pull (v i)) ((z i).faint ((z i).seal (p i))) / pmt i)
    U.f (𝓝 0)

structure Clean (W fee : I → ℝ) (p : z.Cut) : Prop where
  price : ∃ r, Tendsto (fun i => rk (p i) / fee i) U.f (𝓝 r)
  tidy : Tendsto (fun i => (z i).spoil (W i) (p i) / fee i) U.f (𝓝 0)

variable {z U} {W fee pmt : I → ℝ} {p : z.Cut} {v : z.WheelCut}

lemma Flush.dist (h : z.Flush U pmt v p) (epi : ∀ᶠ i in U.f, (z i).shot.barrel.Epic)
    (pay : ∀ᶠ i in U.f, 0 ≤ pmt i) :
    Tendsto (fun i => rdist (v i) ((z i).latch (p i)) / pmt i) U.f (𝓝 0) := by
  refine squeeze_zero' (pay.mono fun _ => div_nonneg (rdist_nonneg ..)) ?_ h.test
  filter_upwards [pay,epi] with i p e
  rw [pull_metric e]
  exact div_le_div_of_nonneg_right (shot_le e ..) p

lemma Flush.clean (h : z.Flush U pmt v p) (ex : z.Exposed U W)
    (scale : ∀ᶠ i in U.f, pmt i = z.ribbon i * fee i)
    (pay : ∀ᶠ i in U.f, 0 ≤ pmt i) :
    z.Clean U W fee p := by
  have rig (i : I) : z.ribbon i ≠ 0 := ((B.fuel S).ribbon_pos (z i).w).ne'
  have minor :
      Tendsto (fun i => gap ((z i).shot.barrel.pull (v i))
        ((z i).faint ((z i).seal (p i))) / pmt i) U.f (𝓝 0) := by
    refine squeeze_zero' (pay.mono fun _ => div_nonneg (gap_nonneg ..)) ?_ h.test
    exact pay.mono fun _ => div_le_div_of_nonneg_right (gap_le_rdist ..)
  constructor
  · obtain ⟨r,pr⟩ := h.price
    refine ⟨r,?_⟩
    have a := (((minor.const_mul 2).add pr).sub h.test)
    rw [mul_zero,zero_add,sub_zero] at a
    refine a.congr' ?_
    filter_upwards [ex.on,ex.epi,scale] with i on e s
    rw [← mul_div_assoc, ← add_div, ← sub_div, pull_metric e, sub_sub_cancel,
      ← (z i).faint_top, on.faint_gap,(z i).seal_price, s,mul_comm, mul_div_mul_left _ _ (rig i)]
  · have a :
        Tendsto (fun i => gap (z i).shot.barrel.ker
          ((z i).faint ((z i).seal (p i))) / pmt i) U.f (𝓝 0) := by
      refine squeeze_zero' (pay.mono fun _ => div_nonneg (gap_nonneg ..)) ?_ minor
      exact pay.mono fun _ => div_le_div_of_nonneg_right
        (gap_mono_left (Mor.ker_le_pull ..) _)
    refine a.congr' ?_
    filter_upwards [ex.film,ex.on,ex.calibrated,scale] with i ef on c s
    obtain ⟨_,f⟩ := ef
    rw [Sight.kerGap f on c,s,mul_comm,mul_div_mul_left _ _ (rig i)]

lemma Clean.focus {l : S.Scope o.p} {a : S.QuakeShape}
    {T : I → Terrain l (fun _ => a)} {f : z.Films W} {m : ℝ}
    (h : z.Clean U W (Films.fee z T) p)
    (pr : f.Primed U T m) (cal : ∀ᶠ i in U.f, (z i).Calibrated) :
    Cameras.Focus f.cameras U (z.play p) (fun i => genRed (W i) (p i)) := by
  have q := h.tidy.mul pr.rate.rate
  rw [zero_mul] at q
  refine q.congr' ?_
  filter_upwards [pr.exposed,pr.rate.on,pr.rate.pos,cal] with i ex on pos c
  change _ = rdist ((z i).shot.feed.pull ((z i).speak (p i)))
    ((z i).glare ((f i).take _))
  rw [ex.reduce,Sight.pullGap ex on c, ← mul_assoc,div_mul_cancel₀ _ pos.ne']

end Actual
end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
