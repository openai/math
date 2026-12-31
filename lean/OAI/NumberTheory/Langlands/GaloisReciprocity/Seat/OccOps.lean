module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.WidthOps
import OAI.NumberTheory.Langlands.Profile.Mass
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Occupancy operations

Consequences of the raw read law. Occupancy is valued in absolute
length units and characterized up to null sets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Seat R K}
variable {C : R.Bundle} {F G : Profile K.G} {w : ℝ} {x y : S.Ink C}

theorem ae_le_of_masks
    (h : ∀ {s : Set K.Z} (hs : MeasurableSet s),
      (F.restrict hs).mass ≤ (G.restrict hs).mass) :
    F.toFun ≤ᵐ[K.κ] G :=
  ae_le_of_forall_setIntegral_le F.integrable G.integrable
    (fun _ hs _ => by simpa only [Profile.mass_restrict] using h hs)

theorem ae_eq_of_masks
    (h : ∀ {s : Set K.Z} (hs : MeasurableSet s),
      (F.restrict hs).mass = (G.restrict hs).mass) :
    F.toFun =ᵐ[K.κ] G :=
  (ae_le_of_masks (fun hs => (h hs).le)).antisymm (ae_le_of_masks (fun hs => (h hs).ge))

theorem restrict_univ (F : Profile K.G) : F.restrict MeasurableSet.univ = F := by
  ext z
  simp

theorem restrict_restrict (F : Profile K.G) {s t : Set K.Z}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (F.restrict hs).restrict ht = F.restrict (hs.inter ht) := by
  ext z
  simp only [Profile.coe_restrict]
  rw [Set.inter_comm]
  rw [Set.indicator_indicator]

theorem restrict_add (F G : Profile K.G) {s : Set K.Z} (hs : MeasurableSet s) :
    (F+G).restrict hs = F.restrict hs + G.restrict hs := by
  ext z
  by_cases h : z ∈ s <;> simp [h]

open scoped NNReal in
theorem restrict_smul (F : Profile K.G) (r : ℝ≥0) {s : Set K.Z} (hs : MeasurableSet s) :
    (r • F).restrict hs = r • F.restrict hs := by
  ext z
  by_cases h : z ∈ s <;> simp [h]

namespace ReadLaw

variable (r : S.ReadLaw)
include r

theorem rk_mask (hx : S.Read C F x) (hw : F.mass < w)
    {s : Set K.Z} (hs : MeasurableSet s) :
    rk (x w ⊓ S.slot C w (F.restrict hs)) =
      ((S.occ C F x).restrict hs).mass :=
  r.occupation _ hx _ hw _ hs

theorem rk_read (hx : S.Read C F x) (hw : F.mass < w) :
    rk (x w) = (S.occ C F x).mass := by
  have h := r.rk_mask hx hw MeasurableSet.univ
  rwa [restrict_univ, restrict_univ, inf_eq_left.mpr (hx.le_slot hw)] at h

theorem occ_mono (hx : S.Read C F x) (hy : S.Read C F y)
    (hw : F.mass < w) (h : x w ≤ y w) :
    (S.occ C F x).toFun ≤ᵐ[K.κ] S.occ C F y := by
  apply ae_le_of_masks
  intro s hs
  rw [← r.rk_mask hx hw, ← r.rk_mask hy hw]
  exact rk_mono (inf_le_inf h le_rfl)

theorem occ_congr (hx : S.Read C F x) (hy : S.Read C F y)
    (hw : F.mass < w) (h : x w = y w) :
    (S.occ C F x).toFun =ᵐ[K.κ] S.occ C F y :=
  (r.occ_mono hx hy hw h.le).antisymm (r.occ_mono hy hx hw h.ge)

theorem occ_mod (hx : S.Read C F x) (hy : S.Read C F y) :
    ∀ᵐ z ∂K.κ, S.occ C F (x ⊔ y) z + S.occ C F (x ⊓ y) z =
      S.occ C F x z + S.occ C F y z := by
  change (S.occ C F (x ⊔ y) + S.occ C F (x ⊓ y)).toFun =ᵐ[K.κ]
    (S.occ C F x + S.occ C F y).toFun
  obtain ⟨w, hw⟩ := exists_gt F.mass
  apply ae_eq_of_masks
  intro s hs
  rw [restrict_add, restrict_add, Profile.mass_add, Profile.mass_add,
    ← r.rk_mask (hx.sup hy) hw, ← r.rk_mask (r.read_inf hx hy) hw,
    ← r.rk_mask hx hw, ← r.rk_mask hy hw,
    Pi.sup_apply, Pi.inf_apply, r.mask_sup hw.le (hx.split hw) (hy.split hw)]
  have m := rk_sup_add_rk_inf (x w ⊓ S.slot C w (F.restrict hs))
    (y w ⊓ S.slot C w (F.restrict hs))
  rwa [inf_inf_inf_comm, inf_idem] at m

open scoped NNReal in
theorem occ_fill (C : R.Bundle) (F : Profile K.G) :
    ∀ᵐ z ∂K.κ, S.occ C F (S.fill C F) z = C.rank * F z := by
  let c : ℝ≥0 := ⟨C.rank, R.rank_nonneg _⟩
  change (S.occ C F (S.fill C F)).toFun =ᵐ[K.κ] (c • F : Profile K.G)
  obtain ⟨w, hw⟩ := exists_gt F.mass
  apply ae_eq_of_masks
  intro s hs
  rw [← r.rk_mask (r.read_fill ..) hw, fill,
    inf_eq_right.mpr (r.slot_mono C (F.mass_nonneg.trans hw.le) (restrict_le ..)),
    r.rk_slot' ((mass_le (restrict_le ..)).trans hw.le),
    restrict_smul, Profile.mass_smul]
  exact mul_comm _ _

theorem occ_le (hx : S.Read C F x) :
    ∀ᵐ z ∂K.κ, S.occ C F x z ≤ C.rank * F z := by
  obtain ⟨w,hw⟩ := exists_gt F.mass
  filter_upwards [r.occ_mono hx (r.read_fill ..) hw (hx.le_slot hw), r.occ_fill C F]
    with z h e using h.trans_eq e

theorem occ_support (hx : S.Read C F x) :
    ∀ᵐ z ∂K.κ, F z = 0 → S.occ C F x z = 0 :=
  (r.occ_le hx).mono fun z h e => le_antisymm (by simpa [e] using h)
    ((S.occ C F x).nonneg_apply z)

theorem occ_widen (h : F.toFun ≤ᵐ[K.κ] G) (hx : S.Read C F x) :
    (S.occ C G x).toFun =ᵐ[K.κ] S.occ C F x := by
  obtain ⟨w, hw⟩ := exists_gt G.mass
  have hw' := (mass_le h).trans_lt hw
  apply ae_eq_of_masks
  intro s hs
  rw [← r.rk_mask hx hw', ← r.rk_mask (r.read_widen h hx) hw,
    r.recast_mask hw.le h (hx.le_slot hw')]

theorem occ_bot (C F) : ∀ᵐ z ∂K.κ, S.occ C F ⊥ z = 0 := by
  have h : (0 : Profile K.G).toFun ≤ᵐ[K.κ] F.toFun :=
    Filter.Eventually.of_forall (fun z => F.nonneg z)
  have hx := S.read_bot C 0
  filter_upwards [r.occ_widen h hx, r.occ_support hx] with z e f
  exact e.trans (f rfl)

theorem occ_crop (hx : S.Read C F x) (G : Profile K.G) :
    ∀ᵐ z ∂K.κ, G z = F z → S.occ C G (S.crop C G x) z = S.occ C F x z := by
  let s := {z | G z = F z}
  have hs : MeasurableSet s := measurableSet_eq_fun G.measurable F.measurable
  suffices e : ((S.occ C G (S.crop C G x)).restrict hs).toFun =ᵐ[K.κ]
      (S.occ C F x).restrict hs by
    filter_upwards [e] with z hz he
    simpa [show z ∈ s from he] using hz
  obtain ⟨w, hw⟩ := exists_gt (F ⊔ G).mass
  have hf := (Profile.mass_le_mass (le_sup_left (a := F))).trans_lt hw
  have hg := (Profile.mass_le_mass le_sup_right).trans_lt hw
  apply ae_eq_of_masks
  intro t ht
  have e : G.restrict (hs.inter ht) = F.restrict (hs.inter ht) := by
    ext z
    rw [Profile.coe_restrict, Profile.coe_restrict]
    by_cases h : z ∈ s ∩ t
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact h.1
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  rw [restrict_restrict, restrict_restrict,
    ← r.rk_mask (r.crop hx G).read hg, ← r.rk_mask hx hf, r.crop_eq hx hw,
    inf_assoc, inf_eq_right.mpr
      (r.slot_mono C (G.mass_nonneg.trans hg.le) (restrict_le ..)), e]

end ReadLaw

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
