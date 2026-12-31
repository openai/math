module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Beam
public import OAI.Analysis.Langlands.Age.Pitch
public import OAI.NumberTheory.Langlands.BlochKato.Surface.Slot
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.SingleToneAge

/-!
# Patches indexed by label and pitch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer

open Analysis.Langlands

open LinearAlgebra.Langlands.MatrixTape BlochKato
open scoped Classical

variable {D : Hub} (b : Glimmer D)


variable (F : GField)

/-- Occupied labels (in reading orientation). -/
abbrev Pad := Set.range (fun g : b.J => F.proj g)

/-- Map onto occupied labels. -/
def pad (g : b.J) : b.Pad F := ⟨F.proj g, g, rfl⟩

/-- Reader for a label. -/
def reader (k : b.Pad F) : b.J := k.property.choose

@[simp]
lemma proj_reader (k) : F.proj (b.reader F k) = k.val := k.property.choose_spec

@[simp]
lemma pad_reader (k) : b.pad F (b.reader F k) = k := Subtype.ext (b.proj_reader ..)

/-- Pitch bins of width 1/20, starting at zero. -/
abbrev Bin := Fin (⌊20*b.m.D⌋₊ + 1)

def band (j : b.Bin) : Set ℝ := Set.Ico (j.val / 20) ((j.val + 1:ℝ) / 20)

lemma band_ordConnected (j) : (b.band j).OrdConnected := Set.ordConnected_Ico

lemma band_iff {x} (hx : 0 ≤ x) (j) : x ∈ b.band j ↔ ⌊20*x⌋₊ = j.val := by
  rw [Nat.floor_eq_iff (by positivity)]
  unfold band; rw [Set.mem_Ico]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma band_exists {x} (hx : x ∈ Set.Ioc 0 b.m.D) : ∃ j, x ∈ b.band j := by
  exact ⟨⟨_,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 (by norm_num)))⟩,
    (b.band_iff hx.1.le _).mpr rfl⟩

lemma band_unique {x j k} (h : x ∈ b.band j) (h' : x ∈ b.band k) : j = k := by
  have hx : 0 ≤ x := le_trans (by positivity) h.1
  rw [b.band_iff hx] at h h'
  exact Fin.ext (h.symm.trans h')

/-- Cells indexing the script. -/
abbrev Lamp := b.Pad F × b.Bin

/-- Target dose profile, one label. -/
def song (k : b.Pad F) : Age F.G :=
  Classical.epsilon fun v : Age F.G => ∀ z, v z =
    if z.2 = k.val⁻¹ then b.dose (b.reader F k) z.1.toAdd else 0

/-- Dose patch. -/
def note (i : b.Lamp F) : Age F.G :=
  (b.song F i.1).cut (b.band i.2)

lemma note_short (i) : Surface.Short (b.note F i) :=
  ⟨_,_,by show ((i.2.val : ℝ) + 1) / 20 - (i.2.val : ℝ)/20 < _; linarith,
    fun z hz => Age.cut_inPitch _ _ z (fun h => hz ⟨h.1,h.2.le⟩)⟩

namespace Valid

variable [Annuli.Pricer] {b} (hb : b.Valid)

include hb

lemma pulse : b.m.toPulse.Basic := hb.good.toBasic


lemma song_apply (k z) :
    b.song F k z = if z.2 = k.val⁻¹ then b.dose (b.reader F k) z.1.toAdd else 0 := by
  obtain ⟨v,hv⟩ := hb.pulse.single_age k.val⁻¹
  rw [song]
  refine Classical.epsilon_spec
    (p := fun v : Age F.G => ∀ z, v z =
      if z.2 = k.val⁻¹ then b.dose (b.reader F k) z.1.toAdd else 0) ?_ z
  refine ⟨|b.m.b (b.reader F k)| • v,fun z => ?_⟩
  rw [Age.smul_apply, hv]
  split
  · exact mul_comm ..
  · simp

lemma song_nonneg (k) : 0 ≤ b.song F k := by
  rw [Age.le_iff]
  intro z
  rw [Age.zero_apply,hb.song_apply]
  split
  · exact mul_nonneg (hb.pulse.nonneg _) (abs_nonneg _)
  · exact le_rfl

lemma song_occurs {k z} (h : b.song F k z ≠ 0) :
    z.2 = k.val⁻¹ ∧ z.1.toAdd ∈ Set.Ioc 0 b.m.D := by
  rw [hb.song_apply] at h
  split at h <;> [skip; contradiction]
  exact ⟨by assumption,hb.pulse.support (left_ne_zero_of_mul h)⟩

lemma song_compact (k) : (b.song F k).Compact := by
  refine ⟨b.m.D,fun z hz => by_contra fun h => ?_⟩
  have h := (hb.song_occurs F h).2
  exact hz ⟨(neg_nonpos.mpr hb.pulse.D_pos.le).trans h.1.le,h.2⟩

lemma note_nonneg (i) : 0 ≤ b.note F i := by
  simpa [note] using Age.cut_mono (b.band i.2) (hb.song_nonneg F i.1)


lemma note_occurs {i z} (h : b.note F i z ≠ 0) :
    z.2 = i.1.val⁻¹ ∧ z.1.toAdd ∈ b.band i.2 := by
  rw [note,Age.cut_apply _ (b.band_ordConnected _)] at h
  split at h <;> [skip; contradiction]
  exact ⟨(hb.song_occurs F h).1, by assumption⟩

lemma note_le_song (i) : b.note F i ≤ b.song F i.1 := by
  rw [Age.le_iff]
  intro z
  rw [note,Age.cut_apply _ (b.band_ordConnected _)]
  split
  · exact le_rfl
  · exact Age.le_iff.mp (hb.song_nonneg F i.1) z

lemma note_compact (i) : (b.note F i).Compact :=
  (hb.song_compact F _).of_le (hb.note_nonneg F _) (hb.note_le_song F _)

lemma note_disjoint {i j} (hne : i ≠ j) : b.note F i ⊓ b.note F j = 0 := by
  refine le_antisymm ?_ (le_inf (hb.note_nonneg F i) (hb.note_nonneg F j))
  rw [Age.le_iff]
  intro z
  rw [Age.inf_apply,Age.zero_apply]
  refine not_lt.mp fun h => hne ?_
  obtain ⟨x,y⟩ := hb.note_occurs F (lt_min_iff.mp h).1.ne'
  obtain ⟨x',y'⟩ := hb.note_occurs F (lt_min_iff.mp h).2.ne'
  exact Prod.ext (Subtype.ext (inv_injective (x.symm.trans x'))) (b.band_unique y y')


lemma sum_bin (k) : ∑ j, b.note F (k,j) = b.song F k := by
  ext z
  rw [Age.sum_apply]
  simp only [note,Age.cut_apply _ (b.band_ordConnected _)]
  by_cases h : b.song F k z = 0
  · simp [h]
  obtain ⟨j,hj⟩ := b.band_exists (hb.song_occurs F h).2
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
    (fun _ _ hn => ite_eq_right (fun hm => hn (b.band_unique hm hj))), ite_eq_left hj]

lemma song_pad {mask n} (hd : b.Descends mask F n) (g z) :
    b.song F (b.pad F g) z =
      if z.2 = (F.proj g)⁻¹ then b.dose g z.1.toAdd else 0 := by
  rw [hb.song_apply,dose,hd.amp (g := b.reader F (b.pad F g)) (h := g) (b.proj_reader ..)]
  rfl

end Valid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer
