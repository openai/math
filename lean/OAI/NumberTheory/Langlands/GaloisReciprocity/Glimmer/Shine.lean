module

public import OAI.NumberTheory.Langlands.BlochKato.Script.Chart
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Lamp
public import OAI.Analysis.Langlands.Age.Motion
import OAI.ArithmeticGeometry.Langlands.Marker.Tag.TagParts

/-!
# The lamp chart shines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open Analysis.Langlands

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)


variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K) (S : Roll K) (n : ℕ)


/-- Pulled dose. -/
def patch (i : b.Lamp (C.F n)) : Age (C.G n) :=
  (b.note _ i).pull _ (C.label_surjective n)

lemma patch_short (i) : Surface.Short (b.patch C n i) := by
  obtain ⟨x,y,h,h'⟩ := b.note_short (C.F n) i
  exact ⟨x,y,h,fun z hz => h' (TimeGroup.map (C.label n) z) hz⟩

/-- Lamp chart. -/
@[instance_reducible]
def lamp : Script.Chart (C.surface S n) (b.lab n) where
  ι := b.Lamp (C.F n)
  finite := inferInstance
  d i := (C.surface S n).rel (b.patch C n i)
  t i := (b.tag n (b.reader _ i.1)).tone (√2)⁻¹

lemma lamp_relative : (b.lamp C S n).Relative := by
  intro; simp [lamp]

namespace Valid

open ArithmeticGeometry.Langlands

variable [Annuli.Pricer] {b} (hb : b.Valid)
include hb

lemma patch_nonneg (i) : 0 ≤ b.patch C n i :=
  fun _ => hb.note_nonneg (C.F n) i _

lemma patch_compact (i) : (b.patch C n i).Compact := by
  obtain ⟨x,h⟩ := hb.note_compact (C.F n) i
  exact ⟨x,fun z hz => h (TimeGroup.map (C.label n) z) hz⟩

lemma patch_disjoint : Pairwise fun i j => b.patch C n i ⊓ b.patch C n j = 0 := by
  intro i j h
  simp [patch,← Age.pull_inf,hb.note_disjoint _ h]

lemma lamp_good : (b.lamp C S n).Good where
  slot i := .rel (hb.patch_nonneg C n i) (b.patch_short ..)
  sep := by
    intro i j h
    simp only [lamp,← map_inf, hb.patch_disjoint C n h,map_zero]
  tone _ := Marker.Tag.good_tone _ (by positivity)

lemma lamp_rel (z x y) :
    (b.lamp C S n).script.rel z x y =
    ∑ k, (b.tag n (b.reader _ k)).tone (√2)⁻¹ x y *
      b.song (C.F n) k (TimeGroup.map (C.label n) z) := by
  simp [Script.rel,Script.Chart.script,lamp,Script.chart,Script.single,
    Fintype.sum_prod_type,patch,Age.pull_apply,← hb.sum_bin,Finset.mul_sum]

variable {C n}

lemma lamp_shines (hd : b.Descends C.mask (C.F n) n) : b.Shines (b.lamp C S n).script where
  valid := (hb.lamp_good C S n).valid
  only := (b.lamp_relative C S n).script
  on {z g} hg := by
    have he : (TimeGroup.map (C.label n) z).2 = ((C.F n).proj g)⁻¹ :=
      by rw [← hg,Reel.record,inv_inv]; rfl
    funext x y
    rw [hb.lamp_rel, Finset.sum_eq_single (b.pad _ g),hb.song_pad _ hd,ite_eq_left he,
      hd.tag (h := g) (b.proj_reader ..),div_eq_mul_inv,← Marker.Tag.smul_tone,
      mul_comm]
    · rfl
    · intro k _ hk
      rw [hb.song_apply,he,ite_eq_right (fun e => hk (Subtype.ext (inv_injective e.symm))),mul_zero]
    · simp
  off {z} hz := by
    funext x y
    rw [hb.lamp_rel]
    refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
    by_contra h
    obtain ⟨_,g,rfl⟩ := k
    have e : C.record n z = (C.F n).proj g := by
      change (TimeGroup.map (C.label n) z).2⁻¹ = _
      rw [(hb.song_occurs _ h).1,inv_inv]
    apply hz
    rw [e,Reel.dye,GField.res_proj]
    exact (hd.mask _).mpr g.property

end Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
