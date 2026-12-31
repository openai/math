module

public import OAI.NumberTheory.Langlands.Stock.Basic
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.SplitExact

/-! Regularity and richness survive stepping. -/
public section
namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S) [W.Sound]

theorem regular {X Y : W.C} (f : Mor X Y) : f.Regular := by
  obtain ⟨s, hs⟩ := Sound.split f.factor f.factor_epic
  obtain ⟨t, ht⟩ := Sound.split f.range.proj f.range.proj_epic
  obtain ⟨r, hr, -⟩ := f.range.short.left_of_right_split t ht
  refine ⟨r ≫ₐ s, ?_⟩
  have e : s ≫ₐ f = f.range.incl := calc
    s ≫ₐ f = s ≫ₐ f.factor ≫ₐ f.range.incl := by rw [f.factor_incl]
    _ = _ := by rw [← Mor.seq_assoc, hs, Mor.aid_seq]
  rw [Mor.seq_assoc, e]
  conv => lhs; lhs; rw [← f.factor_incl]
  rw [Mor.seq_assoc, ← Mor.seq_assoc f.range.incl, hr, Mor.aid_seq, f.factor_incl]

private theorem back {X Y : W.C} (h : len W.C X ≤ len W.C Y) :
    ∃ Z : W.C, Nonempty (IsoA (bip X Z) Y) := by
  obtain ⟨Z, hZ⟩ := Sound.avail (W := W) _ (sub_nonneg.mpr h)
  exact ⟨W.F Z, Sound.rich (by rw [Length.bip, len_eq, hZ, add_sub_cancel])⟩

theorem get_rank_min (X Y : W.C) :
    ∃ f : Mor X Y, (len W.C).rk f = min (len W.C X) (len W.C Y) := by
  rcases le_total (len W.C X) (len W.C Y) with h | h
  · rw [min_eq_left h]
    obtain ⟨Z, ⟨e⟩⟩ := back W h
    exact ⟨bip.inl ≫ₐ e.hom, (len _).rk_monic ((bip.short_inl ..).monic.seq e.hom_monic)⟩
  · rw [min_eq_right h]
    obtain ⟨Z, ⟨e⟩⟩ := back W h
    exact ⟨e.inv ≫ₐ bip.fst, (len _).rk_epic (e.inv_epic.seq (bip.short_inr ..).epic)⟩

end OAI.NumberTheory.Langlands.Stock

namespace OAI.NumberTheory.Langlands.Stock.StepProof

open scoped Ac

variable {I : Type} (U : UFrame I) {H : I → Ac.{0}} [∀ i, Tensor (H i)]
  {S : I → Store.{0}} (W : ∀ i, Stock (H i) (S i)) [∀ i, (W i).Sound]
  [Serre.Available.{0}]

local notation "Q" => U.ranked fun i => C (W i)

theorem raw_split (X Y : (Q).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (hf : ((Q).map X Y f).Epic) :
    ∃ g, (Q).map Y X g ≫ₐ (Q).map X Y f = aid Y := by
  choose g hg using fun i => (W i).regular (f i)
  refine ⟨g, hf.cancel.mp ?_⟩
  rw [← (Q).map_seq, ← (Q).map_seq, Mor.seq_aid]
  exact (Q).map_congr _ _ hg

theorem raw_onto (X Y : (Q).cat) : Function.Surjective ((Q).map X Y) := by
  intro f
  obtain ⟨Z, s, g, hs, e⟩ := (Q).roof f
  obtain ⟨t, ht⟩ := raw_split U W _ _ _ hs.epic
  exact ⟨_, ((Q).map_seq X Z Y t g).trans (by rw [← e, ← Mor.seq_assoc, ht, Mor.aid_seq])⟩

theorem split {X Y : (Q).cat} (f : Mor X Y) (hf : f.Epic) : f.SplitEpi := by
  obtain ⟨f, rfl⟩ := raw_onto U W X Y f
  obtain ⟨g, hg⟩ := raw_split U W X Y f hf
  exact ⟨_, hg⟩

theorem rich {X Y : (Q).cat} (e : len _ X = len _ Y) : Nonempty (IsoA X Y) := by
  choose f hf using fun i => (W i).get_rank_min (X.rep i) (Y.rep i)
  have t := U.ranked_transfers (fun i => C (W i))
  have k := tendsto_nhds_unique (t.rk X Y f)
    (((t X).min (t Y)).congr fun i => (hf i).symm)
  rw [e, min_self] at k
  exact ⟨((len_faithful _).isIso_iff.mpr ⟨k.trans e.symm, k⟩).iso⟩

end OAI.NumberTheory.Langlands.Stock.StepProof
