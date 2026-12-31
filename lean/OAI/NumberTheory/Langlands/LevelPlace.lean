module

public import OAI.NumberTheory.Langlands.OrbitsRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.WeightSum

/-! # Place sectors at Artin levels -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

theorem PlacePt.place_artin_smul {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K] (F : GField) (z : TimeGroup K) (x : PlacePt K) :
    (z • x).place F.base = GalCompact.artin K F z.2 • x.place F.base := by
  apply Place.ext
  intro a
  obtain ⟨a, rfl⟩ := (GalCompact.artin K F z.2).surjective a
  rw [Place.abv_smul, AlgEquiv.symm_apply_apply,
    ← abv_emb, ← abv_emb, LField.base_emb,
    GalCompact.artin_apply, F.emb_proj]
  exact x.abv_smul z _

namespace FundamentalCurve.Tower.Level

open _root_.MeasureTheory

variable {B : Base} {T : Tower B} {L M : T.Level} {F E : GField}

abbrev artin (T : Tower B) (F : GField) : T.Level := lie (LieQuotient.artin T.K F)

theorem artin_mono (T : Tower B) : Monotone (artin T) := LieQuotient.artin_mono T.K

@[expose] def toArtin : (L : T.Level) → artin T F ≤ L → L.K →ₜ* F.G
 | .lie _, h => LieQuotient.toArtin h
 | .full, _ => GalCompact.artin T.K F

@[simp] theorem toArtin_proj (h : artin T F ≤ L) (k : T.K) :
    L.toArtin h (L.proj k) = GalCompact.artin T.K F k := by
  cases L
  · exact LieQuotient.toArtin_proj h k
  · rfl

theorem toArtin_surjective (h : artin T F ≤ L) : Function.Surjective (L.toArtin h) := by
  intro σ
  obtain ⟨k, rfl⟩ := GalCompact.artin_surjective T.K F σ
  exact ⟨_, toArtin_proj h k⟩

@[simp] theorem res_toArtin (h : F ≤ E) (h' : artin T E ≤ L) (k : L.K) :
    GField.res h (L.toArtin h' k) = L.toArtin ((artin_mono T h).trans h') k := by
  obtain ⟨k, rfl⟩ := L.proj_surjective k
  simp

@[simp] theorem toArtin_projOfLE (h : artin T F ≤ L) (H : L ≤ M) (k : M.K) :
    L.toArtin h (projOfLE H k) = M.toArtin (h.trans H) k := by
  obtain ⟨k, rfl⟩ := M.proj_surjective k
  simp

variable [HaveSpectrum] [HaveStabCompat] [B.Valid] [T.Valid]

namespace CompactPt

/-- Sector at a finite Galois field, whenever its Artin group is seen. -/
def sector (x : L.CompactPt) (_h : artin T F ≤ L) : Place F :=
  ((surjective_restrictCompactPt L.le_full x).choose).asPlacePt.place F.base

theorem sector_of_full (h : artin T F ≤ L) (x : (full : T.Level).CompactPt) :
    (restrictCompactPt L.le_full x).sector h = x.asPlacePt.place F.base := by
  suffices ∀ y, restrictCompactPt L.le_full y = restrictCompactPt L.le_full x →
      y.asPlacePt.place F.base = x.asPlacePt.place F.base from
    this _ (surjective_restrictCompactPt L.le_full _).choose_spec
  intro y hy
  obtain ⟨z, hz, ez⟩ := restrictPt_fiber (h := L.le_full)
    (x := x.pt) (y := y.pt) (congrArg pt hy.symm)
  have ex : z • x.asPlacePt = y.asPlacePt := CompactPt.ext ez
  have hz' : L.proj z.2 = 1 := congrArg Prod.snd hz
  rw [← ex, PlacePt.place_artin_smul, ← toArtin_proj h, hz', map_one, one_smul]

theorem sector_full (h : artin T F ≤ full) (x : (full : T.Level).CompactPt) :
    x.sector h = x.asPlacePt.place F.base := by
  simpa using sector_of_full h x

theorem sector_surjective (h : artin T F ≤ L) :
    Function.Surjective (fun x : L.CompactPt => x.sector h) := by
  intro v
  obtain ⟨x, rfl⟩ := PlacePt.place_surjective T.K F.base v
  exact ⟨_, sector_of_full h x.asCompactPt⟩

@[simp] theorem sector_restrictCompactPt (h : artin T F ≤ L) (H : L ≤ M) (x : M.CompactPt) :
    (restrictCompactPt H x).sector h = x.sector (h.trans H) := by
  obtain ⟨x, rfl⟩ := surjective_restrictCompactPt M.le_full x
  rw [restrictCompactPt_trans, sector_of_full, sector_of_full]

@[simp] theorem restrict_sector (e : F ≤ E) (h : artin T E ≤ L) (x : L.CompactPt) :
    (x.sector h).restrict (GField.incl e) = x.sector ((artin_mono T e).trans h) := by
  obtain ⟨x, rfl⟩ := surjective_restrictCompactPt L.le_full x
  rw [sector_of_full, sector_of_full]
  exact x.asPlacePt.place_restrict _ (LField.inclClosure_comp_base (GField.toLField_le.mpr e))

variable (h : artin T F ≤ L)

@[simp] theorem sector_label (x : L.CompactPt) :
    (x.sector h).restrict (algebraMap ℚ F) = Place.ratEquiv.symm x.label := by
  obtain ⟨x, rfl⟩ := surjective_restrictCompactPt L.le_full x
  rw [sector_of_full, label_restrictCompactPt, PlacePt.restrict_rational,
    PlacePt.rational_eq_label]

theorem sector_smul (z : L.Z) (x : L.CompactPt) :
    (z • x).sector h = L.toArtin h z.2 • x.sector h := by
  obtain ⟨x, rfl⟩ := surjective_restrictCompactPt L.le_full x
  obtain ⟨z, rfl⟩ := (quotientPoints L.le_full).surjective z
  change (TimeGroup.map (projOfLE L.le_full) z • (_ : L.CompactPt)).sector h =
    L.toArtin h ((projOfLE L.le_full) z.2) • _
  rw [← restrictCompactPt_smul, sector_of_full, sector_of_full, toArtin_projOfLE]
  exact PlacePt.place_artin_smul ..

theorem isLocallyConstant_sector :
    IsLocallyConstant (fun x : L.CompactPt => x.sector h) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  have hs : IsOpen {z : L.Z | L.toArtin h z.2 = 1} :=
    (isOpen_discrete {1}).preimage ((L.toArtin h).continuous.comp continuous_snd)
  refine ⟨_, x.isOpenMap_orbit _ hs, ⟨1, map_one _, one_smul _ _⟩, ?_⟩
  rintro _ ⟨z, (hz : L.toArtin h z.2 = 1), rfl⟩
  rw [sector_smul, hz, one_smul]

theorem isOpen_sector (v : Place F) : IsOpen {x : L.CompactPt | x.sector h = v} :=
  isLocallyConstant_sector h {v}

theorem isCompact_sector (v : Place F) : IsCompact {x : L.CompactPt | x.sector h = v} :=
  (isCompact_label (Place.ratEquiv (v.restrict (algebraMap ℚ F)))).of_isClosed_subset
    (isOpen_compl_iff.mp (isLocallyConstant_sector h {v}ᶜ)) (by
      rintro x (rfl : x.sector h = v)
      simp)

end CompactPt

open CompactPt

variable (h : artin T F ≤ L)

theorem sector_compactPt_some (p : Nat.Primes) (e : B.P.Eval p) :
    (L.compactPt (some p) e).sector h = B.sector p e F := by
  erw [← restrict_compactPt L.le_full, sector_of_full]
  exact place_eq_sector ..

open _root_.NumberField in
theorem sector_compactPt_none (e : B.infinity.Eval) :
    ∃ w : InfinitePlace F,
      (L.compactPt none e).sector h = w ∧ ComplexEmbedding.IsConj w.embedding (B.conj F e) := by
  rw [← restrict_compactPt L.le_full none e, sector_of_full]
  exact place_conj ..

/-- Law of a sector. As for the absolute place measure, use transitivity on
each finite fiber. No second countability of the tower is needed. -/
theorem compactLaw_sector {p : Option Nat.Primes} (v : Place F)
    (hv : v.restrict (algebraMap ℚ F) = Place.ratEquiv.symm p) :
    (L.compactLaw p).real {x | x.sector h = v} = v.weight := by
  let fiber (w : Place F) := {x : L.CompactPt | x.sector h = w}
  let S := (Place.ratEquiv.symm p).over (algebraMap ℚ F)
  have hS : v ∈ S := (Place.mem_over ..).mpr hv
  have hs : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hS⟩).ne'
  have ht (w) (hw : w ∈ S) : ∃ σ : F.G, σ • v = w :=
    Place.exists_smul_eq (hv.trans ((Place.mem_over ..).mp hw).symm)
  apply mul_left_cancel₀ hs
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_const]
  calc
    _ = ∑ w ∈ S, (L.compactLaw p).real (fiber w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨σ, rfl⟩ := ht w hw
      obtain ⟨k, rfl⟩ := toArtin_surjective h σ
      have e : (((1,k) : L.Z) • ·) ⁻¹' fiber (L.toArtin h k • v) = fiber v := by
        ext
        simp [fiber, sector_smul]
      rw [measureReal_def, measureReal_def, ← measure_preimage_smul _ ((1,k) : L.Z)
        (fiber (L.toArtin h k • v)), e]
    _ = 1 := by
      have e : ⋃ w ∈ S, fiber w = {x : L.CompactPt | x.label = p} := by
        ext
        simp [S, fiber]
      have e' : (L.compactLaw p) {x | x.label = p} = 1 :=
        (ae_iff_prob_eq_one ((isOpen_label _).measurableSet.mem)).mp (ae_compactLaw L p)
      rw [← measureReal_biUnion_finset, e, measureReal_def, e', ENNReal.toReal_one]
      · exact fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ h₁ h₂ =>
          ne ((Eq.symm h₁).trans h₂)
      · exact fun w _ => (isOpen_sector h w).measurableSet
    _ = ∑ w ∈ S, w.weight := by rw [Place.sum_weight_over, Place.weight_rat]
    _ = _ := by
      refine Finset.sum_congr rfl fun w hw => ?_
      obtain ⟨σ, rfl⟩ := ht w hw
      exact v.weight_smul σ

end FundamentalCurve.Tower.Level
end OAI.NumberTheory.Langlands
