module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Grain
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.Bounds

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

/-- A marker with added age slope, as used in `Rim.Law`. -/
def helix (F : Surface K S) (x : (F.slot X).Flag A) (κ : ℝ) : (F.slot X).Flag A :=
  (F.age X).scale κ + x

/-- Rescaled marker, for describing a helix level as a layer. -/
def thread (d : S.Flag A) (κ z : ℝ) : S.Flag A :=
  (d.addConst (-z)).scale κ⁻¹

theorem res_helix (hf : F.SlotLaw) {Y} (m : Shape.Mask Y X) :
    (F.res m).flag (helix F x κ) = helix F ((F.res m).flag x) κ := by
  unfold helix
  rw [(hf.res_exact m).flag_add, Beam.flag_scale, hf.res_age]

theorem Displays.res (hx : Displays F s π C M x) (hf : F.SlotLaw)
    {Y} (m : Shape.Mask Y X) : Displays F s π C M ((F.res m).flag x) := by
  intro b hb Z n h
  rw [← Beam.flag_comp, ← hf.res_trans]
  exact hx b hb _ h

theorem Displays.res_ge (hx : Displays F s π C M x) (hf : F.SlotLaw)
    (hκ : 0 < κ) (z : ℝ) (b : C) :
    (F.res (grain_mask (s:=s) (π:=π) b)).cut ((helix F x κ).ge z) =
      F.layer (grain s π X b) (thread (M b) κ z) := by
  rw [← Beam.ge_flag, res_helix hf,
    hx b b.property _ (.of_forall (fun _ => grain_label))]
  exact Surface.ge_age_slope _ _ hκ z

private theorem layer_real (hf : F.SlotLaw) (d : S.Flag A) :
    F.layer X d = ⨆ t : ℝ, F.early X t ⊓ (F.slot X).st (d.ge t) := by
  rw [hf.layer_eq_iSup]
  refine le_antisymm (iSup₂_le fun t _ => le_iSup_of_le t le_rfl) ?_
  refine iSup_le fun t => ?_
  rcases le_total t 0 with h|h
  · rw [hf.early_bot X h, bot_inf_eq]; exact bot_le
  rcases le_total t 1 with h'|h'
  · exact le_iSup₂_of_le t ⟨h,h'⟩ le_rfl
  · refine le_iSup₂_of_le 1 ⟨zero_le_one, le_rfl⟩ (inf_le_inf ?_ ?_)
    · rw [hf.early_top X le_rfl]; exact le_top
    · rw [← inf_eq_left, ← Screen.st_inf, inf_eq_left.mpr (d.ge_antitone h')]

theorem layer_thread (hf : F.SlotLaw) (d : S.Flag A) (hκ : 0 < κ) (z : ℝ) :
    F.layer X (thread d κ z) =
      ⨆ t : ℝ, F.early X ((t-z)/κ) ⊓ (F.slot X).st (d.ge t) := by
  rw [layer_real hf]
  have h (u : ℝ) : (thread d κ z).ge u = d.ge (u*κ+z) := by
    rw [thread, Score2.toScore_scale, Score.ge_scale _ (inv_pos.mpr hκ),
      Score2.toScore_addConst, Score.ge_addConst, sub_neg_eq_add, div_inv_eq_mul]
  simp_rw [h]
  apply le_antisymm
  · refine iSup_le fun u => le_iSup_of_le (u*κ+z) ?_
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hκ.ne']
  · refine iSup_le fun u => le_iSup_of_le ((u-z)/κ) ?_
    rw [div_mul_cancel₀ _ hκ.ne', sub_add_cancel]

private theorem partition_eq (hf : F.SlotLaw)
    {ι : Type} [Fintype ι] {Y : ι → Shape K} (m : X.Partition Y)
    (v : (F.slot X).Cut A) :
    v = ⨆ i, F.into (m.mask i).starts ((F.res (m.mask i)).cut v) := by
  apply le_antisymm
  · refine (hf.split m).le_iff.mpr fun i =>
      (hf.into_le (m.mask i).starts ..).mp (le_iSup_of_le i le_rfl)
  · exact iSup_le fun i => (hf.into_le (m.mask i).starts ..).mpr le_rfl

theorem head_starts (s : Side) (π : K.G →ₜ* H.G) (X : Shape K) (b : H.G) (u : ℝ) :
    ((grain s π X b).head u).Starts X :=
  (Shape.head_starts ..).trans (grain_mask _).starts

/-- Levels are joins over thresholds of the static markers. The prefixes
in this formula are precisely winding stamps by `Flat.head_flat`. -/
theorem Displays.expansion (hx : Displays F s π C M x) (hf : F.SlotLaw)
    (h : Flat X s π C I a) (hκ : 0 < κ) (z : ℝ) :
    (helix F x κ).ge z =
      ⨆ b : C, ⨆ t : ℝ, F.into (head_starts s π X b ((t-z)/κ)) ⊤ ⊓
        (F.slot X).st ((M b).ge t) := by
  let := Fintype.ofFinite C
  rw [partition_eq hf h.partition ((helix F x κ).ge z)]
  refine iSup_congr fun b => ?_
  rw [hx.res_ge hf hκ, layer_thread hf _ hκ, hf.into_iSup]
  refine iSup_congr fun t => ?_
  let e := (h.partition.mask b).starts
  rw [← Beam.cut_st (F.crop e), hf.into_inf_crop, Surface.early, ← hf.into_trans]

private theorem partition_len (hf : F.SlotLaw)
    {ι : Type} [Fintype ι] {Y : ι → Shape K} (m : X.Partition Y)
    (v : (F.slot X).Cut A) :
    F.len v = ∑ i, F.len ((F.res (m.mask i)).cut v) := by
  unfold Surface.len
  rw [(hf.split m).rk_eq v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, m.mass_mul_weight]
  rfl

private theorem layer_len (hf : F.SlotLaw) (d : S.Flag A) :
    F.len (F.layer X d) =
      X.mass * ((.constant 0 ⊔ (d ⊓ .constant 1)) : S.Flag A).mean := by
  rw [Surface.len, ← hf.layer_clip, hf.rk_layer, ← mul_assoc, hf.mul_slot_rank]
  rw [Score2.toScore_sup, Score2.toScore_inf, Score2.toScore_constant, Score2.toScore_constant]
  exact ⟨le_sup_left, sup_le (Score.constant_mono zero_le_one) inf_le_right⟩

/-- Occupation fraction over the slot, the average of clipped
marker means over deck labels. Independent of ranking. -/
def density (C : Set H.G) [Fintype C] (M : H.G → S.Flag A) (κ z : ℝ) : ℝ :=
  ∑ b : C, (Fintype.card C : ℝ)⁻¹ *
    ((.constant 0 ⊔ (thread (M b) κ z ⊓ .constant 1)) : S.Flag A).mean

private theorem grain_mass [Fintype C] (h : Flat X s π C I a)
    (hπ : Function.Surjective π) (b : C) :
    (grain s π X b).mass = X.mass * (Fintype.card C : ℝ)⁻¹ := by
  have : Nonempty C := ⟨b⟩
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), h.partition.mass_eq]
  symm
  calc
    _ = ∑ _ : C, (grain s π X b).mass :=
      Finset.sum_congr rfl fun i _ => h.equal_mass hπ i b
    _ = _ := by simp [mul_comm]

theorem Displays.len_ge [Fintype C] (hx : Displays F s π C M x)
    (hf : F.SlotLaw) (hπ : Function.Surjective π)
    (h : Flat X s π C I a) (hκ : 0 < κ) (z : ℝ) :
    F.len ((helix F x κ).ge z) = X.mass * density C M κ z := by
  rw [partition_len hf h.partition, density, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hx.res_ge hf hκ, layer_len hf, grain_mass h hπ, mul_assoc]

/-- The occupation lengths are proportional to the full lengths,
with the same fraction both ways. -/
theorem Displays.mass_ge [Fintype C] (hx : Displays F s π C M x)
    (hf : F.SlotLaw) (hπ : Function.Surjective π)
    (h : Flat X s π C I a) (hκ : 0 < κ) (z : ℝ) (t : Side) :
    t.mass (F.occ ((helix F x κ).ge z)) = t.mass X.thick * density C M κ z := by
  let Y := { X with side := t }
  have m : Y.Mask X := .of_forall fun _ _ => rfl
  have h' : Flat Y s π C I a := h
  let v := (helix F ((F.res m).flag x) κ).ge z
  calc
    _ = Y.side.mass (F.occ v) := by
      apply t.mass_congr
      dsimp [v]
      rw [← res_helix hf, Beam.ge_flag]
      filter_upwards [hf.occ_crop m.starts ((helix F x κ).ge z)] with u hu
      exact (hu rfl).symm
    _ = _ := by
      rw [← hf.len_eq]
      exact (hx.res hf m).len_ge hf hπ h' hκ z

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
