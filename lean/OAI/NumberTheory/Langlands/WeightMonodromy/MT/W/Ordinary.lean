module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Query
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Listen identities for ordinary windows

For two readings in one band, the joint with shift (depth d) has
profile `joint`; so by length the corresponding listen has profile
`blend`. These are excess temperatures; the shift is in energy units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

def joint (c : ℝ) (f g : Image) := fade c f ⊔ g
def blend (c : ℝ) (f g : Image) := f ⊓ (g + rate c)

variable {p : ℕ} [Fact p.Prime]
variable {f g h : Image} {c d : ℝ} {A : Node p} {R : ℝ}

lemma joint_blend :
    joint (c+d) (blend c f g) h = joint (c+d) f h ⊓ joint d g h := by
  ext x
  simp only [joint,blend,Pi.inf_apply,Pi.sup_apply,Pi.add_apply,fade,rate,add_div]
  grind

structure InRange (A : Node p) (R : ℝ) (f : Image) : Prop where
  fit : OFit .base A.s f
  band : InBand f (slabBand R (Nat.card A.s.residue))

lemma InRange.of_le (hf : InRange A R f) (hg : OFit .base A.s g) (le : g ≤ᵐ[rays] f) :
    InRange A R g :=
  ⟨hg,hf.band.weaken hg.nonneg le⟩

lemma InRange.fade (hf : InRange A R f) (hc : 0 ≤ c) :
    InRange A R (fade c f) :=
  hf.of_le (hf.fit.fade hc) (hf.fit.fade_le hc)

lemma InRange.sup (hf : InRange A R f) (hg : InRange A R g) :
    InRange A R (f ⊔ g) :=
  ⟨hf.fit.sup hg.fit (narrow_slabBand ..) hf.band hg.band,hf.band.sup hg.band⟩

lemma InRange.joint (hf : InRange A R f) (hg : InRange A R g) (hc : 0 ≤ c) :
    InRange A R (joint c f g) :=
  (hf.fade hc).sup hg

lemma blend_le : blend c f g ≤ᵐ[rays] f := .of_forall fun _ => min_le_left ..

lemma InRange.blend (hf : InRange A R f) (hg : InRange A R g) (hc : 0 ≤ c) :
    InRange A R (blend c f g) := by
  apply hf.of_le _ blend_le
  refine hf.fit.of_le (hf.fit.toFrame.of_le ?_ ?_ blend_le) blend_le
  · exact hf.fit.meas.min (hg.fit.meas.add
      (aemeasurable_const.div continuous_radius.aemeasurable))
  filter_upwards [hf.fit.nonneg,hg.fit.nonneg] with x a b
  exact le_min a (add_nonneg b (rate_nonneg hc x))

namespace Hub

variable {B : Bank} [Basis B] (H : Hub B p)

lemma both_eq (hf : InRange A R f) (hg : InRange A R g)
    {a} (ha : Val A a d) :
    both (H.q A f) (H.q A g) (times a) = H.q A (joint (d * Real.log p) f g) := by
  have ne := mul_nonneg ha.nonneg (logp p).le
  rw [joint,(H.glass _).sup_window (hf.fit.fade ne) hg.fit (hf.joint hg ne).fit,
    pulls_iff.mp (H.pulls hf.fit ha)]
  apply eq_by
  intro m x
  rw [Model.read_both,Model.read_sup,read_pull]
  exact ⟨fun ⟨a,b⟩ => ⟨⟨b.mono (H.floor hg.fit),a⟩,b⟩,fun ⟨⟨_,a⟩,b⟩ => ⟨a,b⟩⟩

open MeasureTheory
lemma listen_eq (hf : InRange A R f) (hg : InRange A R g)
    {a} (ha : Val A a d) :
    listen (H.q A f) (H.q A g) (times a) = H.q A (blend (d * Real.log p) f g) := by
  have ne := mul_nonneg ha.nonneg (logp p).le
  have hs := hf.joint hg ne
  have hb := hf.blend hg ne
  refine Eq.symm (em_eq_of_rk ?_ ?_)
  · rw [le_listen]
    refine ⟨(H.glass _).mono hb.fit hf.fit blend_le,?_⟩
    have k := (H.glass A).mono (hb.fit.fade ne) hg.fit ((hg.fit.nonneg).mono fun x h =>
      max_le (sub_le_iff_le_add.mpr (min_le_right ..)) h)
    exact ((H.pulls hb.fit ha (H.q A g).state id).mp k).2
  · rw [← add_le_add_iff_right (rk (both (H.q A f) (H.q A g) (times a))),
      rk_listen_add,H.both_eq hf hg ha,H.rank hf.fit,H.rank hg.fit,H.rank hb.fit,H.rank hs.fit,
      ← integral_add hf.fit.integrable hg.fit.integrable,
      ← integral_add hb.fit.integrable hs.fit.integrable]
    refine (integral_congr_ae (hg.fit.nonneg.mono fun x hx => ?_)).le
    simp only [blend,joint,Pi.inf_apply,Pi.sup_apply,Pi.add_apply,rate,fade]
    grind

lemma distribute (hf : InRange A R f) (hg : InRange A R g) (hh : InRange A R h)
    {a b z} (ha : Val A a c) (hb : Val A b d) (hz : Val A z (c+d)) :
    both (listen (H.q A f) (H.q A g) (times a)) (H.q A h) (times z) =
    both (H.q A f) (H.q A h) (times z) ⊓ both (H.q A g) (H.q A h) (times b) := by
  have v := hf.blend hg (mul_nonneg ha.nonneg (logp p).le)
  have k := hf.joint hh (mul_nonneg hz.nonneg (logp p).le)
  have t := hg.joint hh (mul_nonneg hb.nonneg (logp p).le)
  rw [H.listen_eq hf hg ha,H.both_eq v hh hz,H.both_eq hf hh hz,H.both_eq hg hh hb,
    ← (H.glass A).inf_window k.fit t.fit (k.sup t).fit,add_mul,joint_blend]

end Hub

lemma lit_blend (p : ℕ) [Fact p.Prime] (R f g i) (hc : 0 ≤ c) :
    lit p R (f ⊓ ((g ⊔ 0) + rate c)) i =
      blend ((p:ℝ)^i*c) (lit p R f i) (lit p R g i) := by
  ext x
  rw [lit_apply, show spread p i _ =
    spread p i f ⊓ ((spread p i g ⊔ 0) + spread p i (rate c)) from rfl,spread_rate]
  have v := rate_nonneg (show 0 ≤ (p:ℝ)^i*c by positivity) x
  simp only [blend,Pi.inf_apply,Pi.add_apply,Pi.sup_apply,Pi.zero_apply,lit_apply]
  split <;> grind

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
