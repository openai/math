module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Grain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Rim
open Filter _root_.MeasureTheory ArithmeticIntersections
open scoped Classical

variable {K : Sky} {H : GField} {L : ℝ}
  {π : K.G →ₜ* H.G} {s : Side} {C : Set H.G}
  {X : Shape K} {I : FBand L} {a : ℝ}

variable {S : Static} {F : Surface K S} {A : Alphabet}
  {x : (F.slot X).Flag A} {M : H.G → S.Flag A} {κ : ℝ}

/-! Construct and identify the flags used in a rim-law hypothesis.
A flag with specified marker on each label fiber exists canonically,
survives any crop, and can be recognized on arbitrary subordinate
partitions. -/

theorem displays_iff_grain (hf : F.SlotLaw) :
    Displays F s π C M x ↔ ∀ b ∈ C,
      (F.res (grain_mask b)).flag x = (F.slot (grain s π X b)).play (M b) := by
  constructor
  · exact fun h b hb => h b hb _ (.of_forall (fun _ => grain_label))
  intro h b hb Y m hy
  have n : Y.Mask (grain s π X b) := by
    filter_upwards [m, hy] with z hm hz hne
    rw [thick_grain, ite_eq_left (hz hne)]
    exact hm hne
  rw [hf.res_trans n (grain_mask b), Beam.flag_comp, h b hb, Beam.flag_play]

theorem Displays.crop_on (hx : Displays F s π C M x) (hf : F.SlotLaw)
    (b : H.G) (hb : b ∈ C) {Y : Shape K} (p : Y.Starts X)
    (hy : ∀ᵐ z ∂K.κ, Y.thick z ≠ 0 → label s π z = b) :
    (F.crop p).flag x = (F.slot Y).play (M b) := by
  have q : Y.Starts (grain s π X b) := by
    filter_upwards [p, hy] with z hp hz
    by_cases hz' : Y.thick z = 0
    · rw [hz']
      exact Profile.nonneg_apply ..
    rw [thick_grain, ite_eq_left (hz hz')]
    exact hp
  have h := (displays_iff_grain hf).mp hx b hb
  unfold Surface.res at h
  rw [hf.crop_trans q (grain_mask b).starts, Beam.flag_comp, h, Beam.flag_play]

theorem Displays.crop (hx : Displays F s π C M x) (hf : F.SlotLaw)
    {Y : Shape K} (p : Y.Starts X) : Displays F s π C M ((F.crop p).flag x) := by
  intro b hb Z m hz
  rw [Surface.res, ← Beam.flag_comp, ← hf.crop_trans]
  exact hx.crop_on hf b hb _ hz

theorem Displays.mono (hx : Displays F s π C M x)
    {C' : Set H.G} (h : C' ⊆ C) : Displays F s π C' M x :=
  fun b hb => hx b (h hb)

theorem exists_displays (hf : F.SlotLaw)
    (X : Shape K) (s : Side) (π : K.G →ₜ* H.G) (C : Set H.G) (M : H.G → S.Flag A) :
    ∃ x : (F.slot X).Flag A, Displays F s π C M x := by
  let := Fintype.ofFinite (Set.univ : Set H.G)
  have h : X.Partition (fun b : (Set.univ : Set H.G) => grain s π X b) :=
    partition_of_labels (.of_forall fun _ _ => trivial)
  let f (b : (Set.univ : Set H.G)) := (F.slot (grain s π X b)).play (M b)
  exact ⟨(hf.split h).paste f, (displays_iff_grain hf).mpr fun b _ =>
    (hf.split h).flag_paste f ⟨b,trivial⟩⟩

theorem Displays.unique (hx : Displays F s π C M x)
    {y : (F.slot X).Flag A} (hy : Displays F s π C M y) (hf : F.SlotLaw)
    (hc : ∀ᵐ z ∂K.κ, X.thick z ≠ 0 → label s π z ∈ C) :
    x = y := by
  let := Fintype.ofFinite C
  apply (hf.split (partition_of_labels hc)).flag_inj
  intro b
  exact ((displays_iff_grain hf).mp hx b b.property).trans
    ((displays_iff_grain hf).mp hy b b.property).symm

/-- To verify a displays hypothesis, it suffices to test projections
on any partition subordinate to label fibers. (No need to discard null
panes nor to confine to C.) -/
theorem displays_of_partition (hf : F.SlotLaw)
    {ι : Type} [Fintype ι] {Y : ι → Shape K}
    (h : X.Partition Y) (β : ι → H.G)
    (hl : ∀ i, ∀ᵐ z ∂K.κ, (Y i).thick z ≠ 0 → label s π z = β i)
    (hx : ∀ i, (F.proj h i).flag x = (F.slot (Y i)).play (M (β i))) :
    Displays F s π C M x := by
  obtain ⟨y, hy⟩ := exists_displays hf X s π Set.univ M
  have eq : x = y := (hf.split h).flag_inj fun i =>
    (hx i).trans (hy (β i) trivial (h.mask i) (hl i)).symm
  rw [eq]
  exact hy.mono (Set.subset_univ _)

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
