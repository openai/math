module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.BakeAPI
public import OAI.NumberTheory.Langlands.VelocityGaussian
import OAI.NumberTheory.Langlands.Stencils
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box

/-!
# Patching bills

Receipt criterion for Cake score levels. If a unit-asymptotic Gaussian
script admits a patch with cheap physical stub and little perturbation
of velocities (dry and wet), the fee carries to actual playback. Access
visibility itself follows from dry patches arbitrarily accurate.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ProbabilityTheory

open ArithmeticIntersections Fwd.Delivery
open scoped Ac

variable {I : Type} {U : UFrame I} {g : I → Geo} {κ : ∀ i, Skyview (g i)}
    {R : Arith} [R.Full] {P : PrimePlaces R} {r : Recipe U g κ} {t : ETape P crumb}
    {c : Cake r t} {b : I → Bins} {w : ℝ} {X : Crumb} {W : Window} {m : r.Script}

section

variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

/-- Eventually centered Gaussian, variances tending to 1. -/
def UnitNormal (U : UFrame I) (d : ∀ i, Score2 (L i)) : Prop :=
  ∃ s : I → NNReal, Tendsto s U.f (𝓝 1) ∧
    ∀ᶠ i in U.f, (d i).law = gaussianReal 0 (s i)

namespace UnitNormal

variable {d : ∀ i, Score2 (L i)}

theorem of_eventually (h : ∀ᶠ i in U.f, (d i).law = gaussianReal 0 1) : UnitNormal U d :=
  ⟨_,tendsto_const_nhds,h⟩

theorem of_real {s : I → ℝ} (hs : Tendsto s U.f (𝓝 1))
    (h : ∀ᶠ i in U.f, (d i).law = gaussianReal 0 (s i).toNNReal) : UnitNormal U d :=
  ⟨fun i => (s i).toNNReal, by simpa using tendsto_real_toNNReal hs, h⟩

variable [∀ i, CutOK (L i)] (hd : UnitNormal U d)
include hd

theorem approx : Bins.Approx U d :=
  let ⟨_,h,k⟩ := hd
  .gaussian h k

variable [Gr.VelocityKit] {M : Type} [CompleteLattice M] [Ranked M]
    {a : GradeAccess L M} {n : I → ℕ} {s : ∀ i, RankStair (n i) (L i)}
    (h : a.Valid U s 1)
include h

theorem law_vel : (a.vel d).law = gaussianReal 0 1 :=
  let ⟨_,q,k⟩ := hd
  h.vel_gaussian q k

theorem ge_vel (z : ℝ) : (a.vel d).ge z = a.gut fun i => (d i).ge z :=
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  h.ge_vel hd.approx (by rw [hd.law_vel h]; exact measure_singleton _)

variable [CutOK M]

theorem law_play (hr : a.Ready (a.vel d)) :
    (a.play d).law = gaussianReal 0 1 :=
  (h.law hr.write).symm.trans (hd.law_vel h)

theorem read_play (hr : a.Ready (a.vel d)) (z : ℝ) :
    a.Read (fun i => (d i).ge z) ((a.play d).ge z) :=
  by rw [GradeAccess.Read, ← hd.ge_vel h z]; exact hr.write z

end UnitNormal
end

namespace Cake

variable (c)

abbrev dVel (w X m) := (c.dry w X).vel (r.dRead X m)
abbrev wVel (w X W j m) := (c.wet w X W).vel (r.wRead X W j m)
abbrev dPlay (w X m) := (c.dry w X).play (r.dRead X m)
abbrev wPlay (w X W j m) := (c.wet w X W).play (r.wRead X W j m)
abbrev Ready (w X m) := (c.dry w X).Ready (c.dVel w X m)

theorem ready_wet (w X W d) : (c.wet w X W).Ready d := ⟨d, fun _ => rfl⟩

theorem play_wet (w X W d) : (c.wet w X W).vel d = (c.wet w X W).play d :=
  Score2.ext (funext fun z => (c.ready_wet w X W _).write z)

/-- Dry patch. -/
structure Patch (w : ℝ) (X : Crumb) (m m' : r.Script) (z δ C : ℝ) : Prop where
  dry : UnitNormal U (r.dRead X m')
  near : dist (c.dVel w X m) (c.dVel w X m') ≤ δ
  stub : r.Stub X m' z δ C

/-- Patch works on own aperture. -/
structure Matches (w : ℝ) (X : Crumb) (W : Window) (m m' : r.Script) (δ : ℝ) : Prop where
  wet : UnitNormal U (r.wRead X W 0 m')
  near : dist (c.wVel w X W 0 m) (c.wVel w X W 0 m') ≤ δ

variable {c} [Gr.VelocityKit]

namespace Valid

open Combinatorics.Langlands

variable (h : c.Valid b) (hw : X.mass < w)
include h hw

lemma dryLevel (hn : UnitNormal U (r.dRead X m)) (hr : c.Ready w X m) (z) :
    c.DLevel w X m z ((c.dPlay w X m).ge z) :=
  hn.read_play (h.dry hw).toValid hr z

lemma wetLevel (hp : openSky U g W.p)
    {j} (hn : UnitNormal U (r.wRead X W j m)) (z) :
    c.wLevel w X W j m z = (c.wPlay w X W j m).ge z :=
  hn.read_play (h.wet hw hp).toValid (c.ready_wet ..) z

omit h hw [Gr.VelocityKit] in
private theorem lift {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {x : L} {u v : RankUnit x} {ε m : ℝ} (hx : rk x = m) (he : rdist u v ≤ ε) :
    rdist u.val v.val ≤ ε * m := by
  rw [RankUnit.rdist_val, ← hx, mul_comm ε]
  exact mul_le_mul_of_nonneg_left he (rk_nonneg _)

omit h hw [Gr.VelocityKit] in
private def Radius (z ε δ : ℝ) : Prop :=
  δ ≤ ε/2 ∧ ∀ {M : Type} [CompleteLattice M] [Ranked M] [CutOK M] {x y : Score2 M},
    x.law = gaussianReal 0 1 → y.law = gaussianReal 0 1 →
      dist x y ≤ δ → rdist (x.ge z) (y.ge z) < ε/2

omit h hw [Gr.VelocityKit] in
private theorem radius (z : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ δ, 0 < δ ∧ Radius z ε δ := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  obtain ⟨η,hi,hs⟩ := Stencil.continuous_level.{0} (gaussianReal 0 1) z (half_pos he)
  exact ⟨_,lt_min (half_pos he) hi,min_le_left ..,
    fun f g h => hs f g (h.trans (min_le_right ..))⟩

private theorem close {z ε δ C}
    (hd : Radius z ε δ) (hn : UnitNormal U (r.dRead X m))
    {m'} (k : c.Patch w X m m' z δ C) {u}
    (hu : rdist ((c.dry w X).gut (fun i => (r.dRead X m' i).ge z)) u ≤ δ) :
    rdist ((c.dVel w X m).ge z) u < ε := by
  have v := (h.dry hw).toValid
  rw [← k.dry.ge_vel v z] at hu
  rw [← add_halves ε]
  exact (rdist_triangle ..).trans_lt (add_lt_add_of_lt_of_le
    (hd.2 (hn.law_vel v) (k.dry.law_vel v) k.near) (hu.trans hd.1))

/-- Visibility already follows from dry patches. -/
theorem ready_patch (hn : UnitNormal U (r.dRead X m))
    (ha : ∀ z, ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ m', c.Patch w X m m' z δ C) :
    c.Ready w X m := by
  have sound := (h.dry hw).toSound
  apply ((c.dry w X).ready_iff sound).mpr
  intro z
  refine sound.visible_of_approx fun ε he => ?_
  obtain ⟨δ,hδ,hd⟩ := radius z he
  obtain ⟨C,hC,m',k⟩ := ha z δ hδ
  obtain ⟨u,v,e,g,-⟩ := h.proxy hw hC k.stub
  exact ⟨_,⟨v,e⟩,h.close hw hd hn k g⟩

omit hw in
/-- Uniform cost criterion from a single successful patch. -/
theorem bill_patch (z : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {w} {X : Crumb}, X.mass < w → ∀ {W : Window}, openSky U g W.p →
      ∀ {m m' C}, 0 < C → UnitNormal U (r.dRead X m) →
        UnitNormal U (r.wRead X W 0 m) → c.Ready w X m →
        c.Patch w X m m' z δ C → c.Matches w X W m m' δ →
        ∃ V, Receipt t w X W.p W.a W.b
          ((c.dPlay w X m).ge z).val ((c.wPlay w X W 0 m).ge z).val V
          (ε * X.mass) (c.factor C * tariff w X) := by
  obtain ⟨δ,hδ,hd⟩ := radius z he
  refine ⟨δ,hδ,?_⟩
  intro w X hw W hp m m' C hC hn hn' hr k k'
  obtain ⟨u,v,e,ed,paid,ew⟩ := h.proxy hw hC k.stub
  refine ⟨v.val, v.le, ?_, paid, ?_⟩
  · apply lift (by rw [rk_box h.tape hw, h.mult, one_mul])
    exact ((h.dry hw).write_rdist (hr.write z) e).symm.trans_le (h.close hw hd hn k ed).le
  · refine (rdist_triangle ..).trans (le_trans
      (add_le_add (lift (ε := ε/2) (m := W.len * X.mass) ?_ ?_) (ew W hp)) ?_)
    · rw [rk_wet_box h.tape hw W.p W.lt.le, h.mult, one_mul]; rfl
    · rw [h.wetLevel hw hp k'.wet z]
      unfold wPlay
      rw [← c.play_wet, ← c.play_wet]
      have s := (h.wet hw hp).toValid
      exact (hd.2 (hn'.law_vel s) (k'.wet.law_vel s) k'.near).le
    · rw [← add_assoc, mul_left_comm W.len δ, ← add_mul]
      have i : ε/2 + δ ≤ ε := (add_le_add le_rfl hd.1).trans (add_halves ε).le
      rw [mul_left_comm (W.b - W.a) ε]
      exact add_le_add (mul_le_mul_of_nonneg_right i (mul_pos W.pos X.mass_pos).le) le_rfl

end Valid
end Cake

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
