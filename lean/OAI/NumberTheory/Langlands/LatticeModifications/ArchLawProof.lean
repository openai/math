module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ReadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.DetectorAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.LatticeModifications.RipeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.PowerGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Ping
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.Sizes
import OAI.NumberTheory.Langlands.EN.Direction

/-!
# The real coordinate resolution estimates
-/

open Real Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications
open EN Compression

namespace ArchGrid
variable {I : Type} {U : UFrame I} {m : I → Micro}
  (hm : BigMicro U m)
  {F : Type} [Field F] [NumberField F]
  (S : FieldSetup F) (q : Gears) (x : Chip) {B : ℝ} (hb : 0 < B)

private lemma ap {p q : I → Prop} (f : ∀ᶠ i in U.f, p i → q i)
    (h : ∀ᶠ i in U.f, p i) : ∀ᶠ i in U.f, q i :=
  h.mp f

private lemma det :
    ∀ᶠ i in U.f, 0 < (m i).detBlur ∧
      log (m i).detBlur ≤ (m i).lg ^ 3 - 0.75 * (m i).lg - log (m i).gain :=
  .of_forall fun _ => ⟨Micro.detBlur_pos _,Speed.log_dyad_le _⟩

include hm hb

private lemma room :
    ∀ᶠ i in U.f, Range (m i) (scale q x (m i)) (m i).coarse B := by
  have d := det (U := U) (m := m)
  refine ap (ap (ap (ap (.of_forall fun i =>
    @Range.mk (m i) (scale q x (m i)) (m i).coarse B hb) ?_) ?_) ?_) ?_
  · growth unfold [Micro.coarse,Micro.bandwidth] [hm.scale,hb]
  · growth unfold [Micro.coarse,Micro.bandwidth] [hm.scale,hb]
  · growth unfold [scale,Micro.coarse,Micro.bandwidth,sep] [hm.scale,d,hm.gain,hm.scan q x]
  · have fee : toll B * (8*B*B) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have e : ∀ᶠ i in U.f, 2*B * (200*(m i).detBlur) < 1/2 := by
      growth [hm.scale,d,hm.gain,hb]
    filter_upwards [e] with i h
    linarith

lemma headset [DetectorAPI] : ∃ γ, ∀ᶠ i in U.f, Headset S q x (m i) B γ := by
  obtain ⟨D,v⟩ := volumes S.Main hb
  obtain ⟨γ,hγ,gap⟩ := DetectorAPI.detector (Nat.card S.Main) D
  obtain ⟨C,K,law⟩ := gap (γ/4) (by positivity)
  have smoke : ∀ᶠ i in U.f, (m i).smoke * ((m i).lg^220)^K ≤ 1 := by
    growth unfold [Micro.smoke] [hm.scale]
  have budget : ∀ᶠ i in U.f,
      (m i).lg^11 + (m i).lg^12 + C ≤ ((m i).lg^10)^2 := by
    growth [hm.scale]
  have listener : ∀ᶠ i in U.f, Listener (m i) S.Main (scale q x (m i)) B γ := by
    have blur : ∀ᶠ i in U.f,
        (m i).detBlur ≤ (m i).smoke * (100 * (m i).coarse) := by
      growth unfold [Micro.smoke,Micro.coarse,Micro.bandwidth]
        [hm.scale,det (U := U) (m := m),hm.gain]
    have soot : ∀ᶠ i in U.f, 5 * (m i).soot * (m i).lg ^ 10 ≤ γ / 8 := by
      growth unfold [Micro.soot] [hm.scale,hγ]
    have two : ∀ᶠ i in U.f, 2 ≤ (m i).lg^220 := by growth [hm.scale]
    filter_upwards [room hm q x hb, smoke,budget,blur,soot,two] with i room e b g u t
    exact ⟨scale_pos ..,room,hγ,u,g,D,C,K,v,b,⟨t,(m i).smoke_pos,e⟩,law⟩
  refine ⟨γ,ap (ap (ap (.of_forall fun i => @Headset.mk _ _ _ S q x (m i) B γ) listener) ?_) ?_⟩
  · growth [hm.scale,hγ,detector_loud hm S.chassis x]
  · growth [hm.scale,hγ]

end ArchGrid

open ArchGrid

public theorem Fleet.Rigorous.archLaw [GenericKit.{0}] [VelocityKit.{0}]
    {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
    [ShellAPI] [ShellBaseAPI] [SpliceAPI] [RipeAPI]
    [RealAPI] [ReadAPI] [DetectorAPI] [ThermalAPI]
    (hf : f.Rigorous) : f.ArchLaw := by
  intro _ _ _ S hs x B hb
  apply all_big
  intro I U m hm
  let q := f.gears S.chassis
  obtain ⟨γ,g⟩ := headset hm S q x hb
  have conf := settings hm S.chassis x q f.tuner (hm.ripe_msg ..)
    (hm.lightweight x S.chassis)
  have ruler : ∀ᶠ i in U.f, ∀ ℓ, Wide x (m i) ℓ → Ruler S q x (m i) ℓ (toll B) :=
    uniformWide (fun _ hl => ruler S q x hs hm hl (toll_pos hb))
  filter_upwards [g,conf,ruler] with i ping c r
  intro _ _ _ _ _ _ _ _ D hd ℓ hl
  have a := hf.consistent hd
  have cfg : Drive S.chassis D.tuner q x (m i) D.choir :=
    ⟨by rw [a.tuner]; exact c,a.choir,a.speed ..⟩
  have cool : CoolLaw := fun H _ _ p => coolDir_speed_sq H p
  exact ⟨fun hp => cfg.gentle (r ℓ hl) hp,
    fun sy _ _ _ _ _ hp => cfg.gentle_worker (r ℓ hl) sy hp,
    fun ha => cfg.sharp (r ℓ hl) ha,
    fun ha => cfg.separates cool (r ℓ hl) ping ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications
