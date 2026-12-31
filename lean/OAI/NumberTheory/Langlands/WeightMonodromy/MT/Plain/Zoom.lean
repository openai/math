module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Base
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frozen
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Full
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Pull

/-! Ordinary windows in the zoom. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open ArithmeticGeometry.Langlands

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


def zoom (C : Input T G) (Z : Zoom G) : SetUp (zoomBank (makeBank C) Z) p :=
  ⟨fun A => freeze Z (window C A)⟩

variable [PictureAPI] [EmMetricTheorem]
variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r

lemma zoom_series (Z : Zoom G) (A : Sample p n) (hf : OFit .zoom A f) :
    Series Z (fun i => (base C).w A (Zoom.t i • f)) ((zoom C Z).w A f) :=
  frozen (B := makeBank C) Z (glass C r A) (margin_pos A) hf

lemma zoom_law (Z : Zoom G) [UltraResults] [MeltAPI] : Law (zoom C Z) .zoom where
  glass A := frozen_glass (B := makeBank C) Z (glass C r A) (margin_pos A)
  pull h A D w c hw d hd _ hf hg := by
    have hd0 : 0 ≤ d := by
      rw [← pRad_le_pRad (p := p),← hd.norm_eq,pRad_zero]
      exact c.prop
    have : Control Z.geo := Z.ul.control
    have : Split Z.geo := Z.ul.split
    have sx : Series Z (fun i => window C A (spend .base p d (Zoom.t i • _))) _ :=
      frozen_spend (B := makeBank C) Z (glass C r A) (margin_pos A) hf hd0
    obtain ⟨a,-,ha,k⟩ := pulls_margin C r h A D w c hw hd
    refine sx.pulls (zoom_series C r Z D hg) w ?_
    filter_upwards [hg.tiny (margin_pos D),hf.tiny (margin_pos A),hf.energy_tiny ha]
      with i hi hj he
    exact k _ hi hj he

lemma zoom_full (Z : Zoom G) (A : Sample p 0) (y : A → Whole p)
    (hy : ∀ x, Ball.proj p 0 (y x) = A.embed x)
    {q} (hq : IsTap q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a)
    {a} (hf : Mask f (Set.Icc a (a + A.width))) :
    Z.ul.Rep
      (fun i => C.ray (labOf A).lab (Zoom.t i • q) (Zoom.t i • f) (fun _ x => y x))
      ((zoom C Z).w A (f + slab (Set.Icc a (a + A.width)) q)).state := by
  let I := Set.Icc a (a + A.width)
  have hi : Narrow A.width I := ⟨_,Set.Subset.rfl⟩
  have hg : OFit .zoom A (f + slab I q) :=
    .of_mask (hf.add (mask_slab hi measurableSet_Icc hq.reg hn)) hi (by simp)
  refine GeoUL.RepAt.congr (zoom_series C r Z A hg).rep ?_
  obtain ⟨fresh,d,hd,k⟩ := same_lift C r A y hy
  filter_upwards [hg.tiny (margin_pos A),hg.energy_tiny hd] with i hi he
  have ht := (Zoom.t_pos i).le
  symm
  rw [full C A fresh (hq.smul ht) (hn.mono fun _ => mul_nonneg ht) (hf.smul ht),
    show slab I (Zoom.t i • q) = Zoom.t i • slab I q from funext fun x => by
      by_cases h : x.2 ∈ I <;> simp [h],
    ← smul_add]
  exact k _ hi he

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain
