module

public import OAI.NumberTheory.Langlands.TensorBattery
public import OAI.NumberTheory.Langlands.TFun.ArrowCofinal
public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Stable splitting

If a coefficient functor has transverse projections on the target, then among
objects covered by subquotients, equal lengths and all short exact sequences
stably identify and split respectively, using batteries *from the source*.
Any single arrow after stabilization is from the source, up to isomorphisms.

The basic hypothesis used is `TFun.Compresses`. For deduction from transverse
projections see `StableWire`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter

variable {A K : Ac} [Tensor A] [Tensor K] [Abel K]
variable {U V Z : K} {X Y : A}

/-- There is a row p mapping the subobject i bijectively onto a target. -/
def HasRow {K : Ac} {U V : K} (i : Mor U V) (Z : K) : Prop :=
  ∃ p : Mor V Z, Mor.IsIso (i ≫ₐ p)

namespace TFun

/-- Subquotient of object from source. -/
def Covered (j : TFun A K) (U : K) : Prop :=
  ∃ (X : A) (V : K) (i : Mor V (j X)) (p : Mor V U), i.Monic ∧ p.Epic

variable [Measured K]

structure Compresses (j : TFun A K) (r : A → ℝ) : Prop where
  mass (X : A) : len K (j X) = r X
  all_sizes (x : ℝ) : 0 ≤ x → ∃ X : A, r X = x

  ambient : ∀ {U : K} {X : A} {i : Mor U (j X)} (Y : A),
    i.Monic → len K U = r Y →
      ∃ W : A, r W = 1 ∧ HasRow (i ▷ₐ j W) (j Y ⊗ₒ j W)

end TFun

section Basic

variable {C D : Ac} {X Y Z : C} {i : Mor X Y}

theorem HasRow.map (h : HasRow i Z) (F : AF C D) :
    HasRow (F.map i) (F Z) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨F.map p, by rw [← F.map_seq]; exact F.map_isIso hp⟩

theorem HasRow.of_comm {X' Y' Z' : C} {i' : Mor X' Y'}
    (h : HasRow i Z)
    (x : IsoA X' X) (y : Mor Y' Y) (z : IsoA Z' Z)
    (hi : i' ≫ₐ y = x.hom ≫ₐ i) :
    HasRow i' Z' := by
  obtain ⟨p, hp⟩ := h
  refine ⟨y ≫ₐ p ≫ₐ z.inv, ?_⟩
  rw [← Mor.seq_assoc, hi, Mor.seq_assoc, ← Mor.seq_assoc i]
  exact x.hom_isIso.seq (hp.seq z.inv_isIso)

theorem HasRow.split (h : HasRow i Z) : ∃ s, i ≫ₐ s = aid _ := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p ≫ₐ hp.iso.inv, by rw [← Mor.seq_assoc]; exact hp.iso.hom_inv⟩


variable [Abel C]

/-- Make a pair of coordinates in a short exact sequence. -/
theorem ShortExactA.lift_isIso {p : Mor Y Z} (h : ShortExactA i p)
    {X' Z' : C} {r : Mor Y X'} {s : Mor Z Z'}
    (hr : Mor.IsIso (i ≫ₐ r)) (hs : s.IsIso) :
    Mor.IsIso (bip.lift r (p ≫ₐ s)) := by
  rw [Mor.isIso_iff]
  constructor
  · refine Mor.monic_iff.mpr fun y hy => ?_
    rw [bip.lift_apply, Mor.seq_apply, bip.pair_eq_zero] at hy
    obtain ⟨hx, hp⟩ := hy
    obtain ⟨x, rfl⟩ := h.exact.exists_of_eq_zero (hs.monic.eq_zero.mp hp)
    rw [← Mor.seq_apply] at hx
    rw [hr.monic.eq_zero.mp hx, Mor.map_zero]
  · intro t
    obtain ⟨y, hy⟩ := (h.epic.seq hs.epic) (bip.snd.act t)
    obtain ⟨x, hx⟩ := hr.epic (bip.fst.act t - r y)
    rw [Mor.seq_apply] at hy hx
    refine ⟨i x + y, ?_⟩
    rw [bip.lift_apply, Mor.seq_apply, Mor.map_add, Mor.map_add, h.exact.apply_eq_zero,
      zero_add, hy, hx, sub_add_cancel]
    simp

theorem ShortExactA.section_of_row {p : Mor Y Z} (h : ShortExactA i p)
    {X' : C} (hi : HasRow i X') : ∃ s, s ≫ₐ p = aid _ := by
  obtain ⟨r, hr⟩ := hi
  have he := h.lift_isIso hr (.aid Z)
  rw [Mor.seq_aid] at he
  refine ⟨bip.inr ≫ₐ he.iso.inv, ?_⟩
  have hp : he.iso.hom ≫ₐ bip.snd = p := bip.lift_snd ..
  rw [Mor.seq_assoc]
  have heq : he.iso.inv ≫ₐ p = bip.snd := by
    calc
      _ = he.iso.inv ≫ₐ he.iso.hom ≫ₐ bip.snd := Mor.pre _ hp.symm
      _ = _ := he.iso.inv_hom_seq _
  rw [heq, bip.inr_snd]

end Basic

theorem FitsIn.map {U V : A} (h : FitsIn U V) {B : Ac} [Tensor B] (j : TFun A B) :
    FitsIn (j U) (j V) := by
  obtain ⟨W, ⟨e⟩⟩ := h
  exact ⟨_, ⟨(j.mul U W).trans (j.iso e)⟩⟩

section Row

variable {C : Ac} [Tensor C] {U V Z B D : C} {i : Mor U V}

theorem HasRow.merge
    (h : HasRow ((i ▷ₐ B) ▷ₐ D) ((Z ⊗ₒ B) ⊗ₒ D))
    {W : C} (e : IsoA W (B ⊗ₒ D)) : HasRow (i ▷ₐ W) (Z ⊗ₒ W) := by
  have h' : HasRow (i ▷ₐ (B ⊗ₒ D)) (Z ⊗ₒ (B ⊗ₒ D)) := by
    apply h.of_comm (tAssoc ..).symm (tAssoc ..).inv (tAssoc ..).symm
    rw [IsoA.symm_hom]
    apply (tAssoc U B D).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← Mor.seq_assoc]
    have he := tAssoc_nat i (aid B) (aid D)
    rw [tMap_aid] at he
    rw [← he, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]
  refine h'.of_comm ((tLeft U).iso e) (V ◁ₐ e.hom) ((tLeft Z).iso e) ?_
  exact (wr_seq_wl ..).trans (wl_seq_wr ..).symm

theorem HasRow.fits (h : HasRow (i ▷ₐ B) (Z ⊗ₒ B)) (h' : FitsIn B D) :
    HasRow (i ▷ₐ D) (Z ⊗ₒ D) := by
  obtain ⟨W, ⟨e⟩⟩ := h'
  exact HasRow.merge (h.map (tRight W)) e.symm

end Row

namespace TFun

theorem covered (j : TFun A K) (X : A) : j.Covered (j X) :=
  ⟨X, _, aid _, aid _, (Mor.IsIso.aid _).monic, (Mor.IsIso.aid _).epic⟩

theorem Covered.of_epi {j : TFun A K} (h : j.Covered U)
    {f : Mor U V} (hf : f.Epic) : j.Covered V := by
  obtain ⟨X, Z, i, p, hi, hp⟩ := h
  exact ⟨X, Z, i, p ≫ₐ f, hi, hp.seq hf⟩

namespace Compresses

open CategoryTheory.Langlands

variable [Measured K] [TensorMeasured K] {j : TFun A K} {r : A → ℝ}
variable (h : j.Compresses r)
include h

theorem mass_mul (X Y) : r (X ⊗ₒ Y) = r X * r Y := by
  rw [← h.mass, ← h.mass, ← h.mass, ← (len K).iso (j.mul X Y), len_tObj]

theorem mass_unit : r (tUnit A) = 1 := by
  rw [← h.mass, ← (len K).iso j.unit, len_tUnit]

theorem neBot : (batteryFilter r).NeBot :=
  batteryFilter.neBot h.mass_unit h.mass_mul

/-- After amplification a covered object embeds in an actual image object. -/
theorem embedding (hu : j.Covered U) :
    ∃ W X, r W = 1 ∧ ∃ e : Mor (U ⊗ₒ j W) (j X), e.Monic := by
  obtain ⟨X, Z, i, p, hi, hp⟩ := hu
  -- Project isomorphically on the kernel to split the quotient.
  obtain ⟨Y, hy⟩ := h.all_sizes _ ((len K).nonneg p.ker.obj)
  obtain ⟨W, hw, ht⟩ := h.ambient Y (p.ker.incl_monic.seq hi) hy.symm
  have ht' : HasRow (p.ker.incl ▷ₐ j W) (j Y ⊗ₒ j W) := by
    refine ht.of_comm (.refl _) (i ▷ₐ j W) (.refl _) ?_
    rw [IsoA.refl_hom, Mor.aid_seq, wr_seq]
  have hs := tRight_exact (j W) (show ShortExactA p.ker.incl p from
    ⟨p.ker.incl_monic, p.exact_ker, hp⟩)
  obtain ⟨s, hps⟩ := hs.section_of_row ht'
  have hm : s.Monic := Mor.Monic.of_seq (hps.symm ▸ (Mor.IsIso.aid _).monic)
  refine ⟨W, X ⊗ₒ W, hw, s ≫ₐ (i ▷ₐ j W) ≫ₐ (j.mul X W).hom,
    hm.seq (((tRight_exact _).map_monic hi).seq (j.mul _ _).hom_monic)⟩

/-- Row on any subobject of a covered object. -/
theorem row (hv : j.Covered V) {i : Mor U V} (hi : i.Monic)
    (Y : A) (hy : len K U = r Y) :
    ∀ᶠ W in batteryFilter r, HasRow (i ▷ₐ j W) (j Y ⊗ₒ j W) := by
  obtain ⟨B, X, hb, e, he⟩ := h.embedding hv
  have he' : Mor.Monic ((i ▷ₐ j B) ≫ₐ e) := ((tRight_exact _).map_monic hi).seq he
  have hy' : len K (U ⊗ₒ j B) = r (Y ⊗ₒ B) := by rw [len_tObj, h.mass, h.mass_mul, hy]
  obtain ⟨D, hd, hs⟩ := h.ambient _ he' hy'
  have ht : HasRow ((i ▷ₐ j B) ▷ₐ j D) ((j Y ⊗ₒ j B) ⊗ₒ j D) := by
    refine hs.of_comm (.refl _) (e ▷ₐ j D) ((tRight _).iso (j.mul Y B)) ?_
    rw [IsoA.refl_hom, Mor.aid_seq, wr_seq]
  have hbd : r (B ⊗ₒ D) = 1 := by rw [h.mass_mul, hb, hd, mul_one]
  exact (batteryFilter.fits hbd).mono fun _ hf =>
    (ht.merge (j.mul B D).symm).fits (hf.map j)

theorem iso_target (hu : j.Covered U) (Y : A) (hy : len K U = r Y) :
    ∀ᶠ W in batteryFilter r, Nonempty (IsoA (U ⊗ₒ j W) (j Y ⊗ₒ j W)) := by
  apply (h.row hu (Mor.IsIso.aid U).monic Y hy).mono
  rintro W ⟨p, hp⟩
  exact ⟨hp.iso⟩

/-- Any two covered objects of the same length are stably isomorphic. -/
theorem iso (hu : j.Covered U) (hv : j.Covered V) (he : len K U = len K V) :
    ∀ᶠ W in batteryFilter r, Nonempty (IsoA (U ⊗ₒ j W) (V ⊗ₒ j W)) := by
  obtain ⟨Y, hy⟩ := h.all_sizes _ ((len K).nonneg V)
  apply ((h.iso_target hu Y (he.trans hy.symm)).and (h.iso_target hv Y hy.symm)).mono
  rintro W ⟨⟨e⟩, ⟨f⟩⟩
  exact ⟨e.trans f.symm⟩

/-- Every mono into a covered object stably splits. -/
theorem mono (hv : j.Covered V) {i : Mor U V} (hi : i.Monic) :
    ∀ᶠ W in batteryFilter r, ∃ s, (i ▷ₐ j W) ≫ₐ s = aid _ := by
  obtain ⟨Y, hy⟩ := h.all_sizes _ ((len K).nonneg U)
  exact (h.row hv hi Y hy.symm).mono fun _ => HasRow.split

/-- Every epi out of a covered object stably splits. -/
theorem epi (hu : j.Covered U) {p : Mor U V} (hp : p.Epic) :
    ∀ᶠ W in batteryFilter r, ∃ s, s ≫ₐ (p ▷ₐ j W) = aid _ := by
  have hs : ShortExactA p.ker.incl p := ⟨p.ker.incl_monic, p.exact_ker, hp⟩
  obtain ⟨Y, hy⟩ := h.all_sizes _ ((len K).nonneg p.ker.obj)
  exact (h.row hu hs.monic Y hy.symm).mono fun W =>
    (tRight_exact (j W) hs).section_of_row

theorem row_some (hv : j.Covered V) {i : Mor U V} (hi : i.Monic) :
    ∀ᶠ W in batteryFilter r, ∃ X, HasRow (i ▷ₐ j W) (j X) := by
  obtain ⟨X, hx⟩ := h.all_sizes _ ((len K).nonneg U)
  apply (h.row hv hi X hx.symm).mono
  rintro W ⟨p, hp⟩
  refine ⟨X ⊗ₒ W, p ≫ₐ (j.mul X W).hom, ?_⟩
  rw [← Mor.seq_assoc]
  exact hp.seq (j.mul X W).hom_isIso

theorem iso_some (hu : j.Covered U) :
    ∀ᶠ W in batteryFilter r, ∃ X, Nonempty (IsoA (U ⊗ₒ j W) (j X)) := by
  apply (h.row_some hu (Mor.IsIso.aid U).monic).mono
  rintro W ⟨X, p, hp⟩
  exact ⟨X, ⟨hp.iso⟩⟩

open bip

omit [Measured K] [TensorMeasured K] h in
private theorem arrow_aux
    {N I C : K} {n : Mor N U} {p : Mor U I} {i : Mor I V} {q : Mor V C}
    (a : ShortExactA n p) (b : ShortExactA i q)
    (hx : HasRow n (j X)) (hy : HasRow i (j Y)) {Z : A} (z : IsoA C (j Z)) :
    ∃ (B D : A) (f : Mor B D) (e : IsoA U (j B)) (d : IsoA V (j D)),
      (p ≫ₐ i) ≫ₐ d.hom = e.hom ≫ₐ j.map f := by
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  refine ⟨bip X Y, bip Y Z, snd ≫ₐ inl,
    (a.lift_isIso hx hy).iso.trans (j.bipIso X Y).symm,
    (b.lift_isIso hy z.hom_isIso).iso.trans (j.bipIso Y Z).symm, ?_⟩
  dsimp only [IsoA.trans_hom, Mor.IsIso.iso_hom, IsoA.symm_hom]
  have hi : i ≫ₐ (bip.lift y (q ≫ₐ z.hom)) = (i ≫ₐ y) ≫ₐ inl := by
    apply bip.ext_in
    · simp
    · rw [Mor.seq_assoc, lift_snd, ← Mor.seq_assoc, b.exact.seq_eq_zero, Mor.zero_seq]
      simp
  rw [AF.map_seq, Mor.seq_assoc, ← Mor.seq_assoc i, hi]
  simp

/-- Single arrow stably from the source. Apply row coordinates on the kernel and
image, and a matching on the cokernel, to identify with a standard arrow. -/
theorem arrow (hu : j.Covered U) (hv : j.Covered V) (g : Mor U V) :
    ∀ᶠ W in batteryFilter r,
      ∃ (X Y : A) (f : Mor X Y) (e : IsoA (U ⊗ₒ j W) (j X)) (d : IsoA (V ⊗ₒ j W) (j Y)),
        (g ▷ₐ j W) ≫ₐ d.hom = e.hom ≫ₐ j.map f := by
  apply (((h.row_some hu g.ker.incl_monic).and (h.row_some hv g.range.incl_monic)).and
    (h.iso_some (hv.of_epi g.range.proj_epic))).mono
  rintro W ⟨⟨⟨X, hx⟩, ⟨Y, hy⟩⟩, Z, ⟨z⟩⟩
  rw [← g.factor_incl, wr_seq]
  exact arrow_aux (tRight_exact (j W) g.short_factor)
    (tRight_exact (j W) g.range.short) hx hy z

theorem arrowCofinal [Abel A] [Measured A] (hd : j.toAF.SubquotDense)
    (hs : j.toAF.Scales 1) : j.ArrowCofinal := by
  have := h.neBot
  refine ⟨hs, fun {U V} g => ?_⟩
  obtain ⟨W, hw, X, Y, q⟩ :=
    ((batteryFilter.mass r).and (h.arrow (hd U) (hd V) g)).exists
  exact ⟨W, X, Y, by rw [← hs.len_eq, h.mass, hw], q⟩

end Compresses
end TFun
end OAI.NumberTheory.Langlands
