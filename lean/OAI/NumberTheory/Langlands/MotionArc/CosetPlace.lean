module

public import OAI.NumberTheory.Langlands.PointRestrict

/-!
# Double cosets and place orbits

Double cosets (field stabilizer on left; extension group on right)
are naturally labelled by places of the extension over the given place.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.MotionArc

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  (a : MotionArc K ι ι') (x : PlacePt K)

/-- Point associated with a coset representative. -/
def cosetPt (r : ZF K ι) : PlacePt K :=
  ((1, a.k) : TimeGroup K)⁻¹ • (ZF.subtype K ι r)⁻¹ • x

/-- Label of a double coset. -/
def cosetPlace (r : ZF K ι) : Place E :=
  (a.cosetPt x r).place ι'

theorem cosetPlace_restrict (r) :
    (a.cosetPlace x r).restrict a.f.base = x.place ι := by
  rw [cosetPlace, ← PlacePt.place_arc _ a 1, cosetPt, smul_inv_smul,
    ← map_inv, PlacePt.place_smul]

theorem exists_cosetPlace (w : Place E) (h : w.restrict a.f.base = x.place ι) :
    ∃ r, a.cosetPlace x r = w := by
  obtain ⟨y, rfl⟩ := PlacePt.place_surjective K ι' w
  rw [← y.place_arc a 1] at h
  obtain ⟨r, rfl⟩ := (PlacePt.place_eq_place ..).mp h
  exact ⟨r, by rw [cosetPlace, cosetPt, inv_smul_smul, inv_smul_smul]⟩

theorem smul_cosetPt_eq (r s : ZF K ι) (z : ZF K ι') :
    ZF.subtype K ι' z • a.cosetPt x r = a.cosetPt x s ↔
    s * a.map z * r⁻¹ ∈ x.DF ι := by
  rw [PlacePt.mem_DF, PlacePt.mem_D, map_mul, map_mul, map_inv, subtype_map]
  unfold cosetPt
  simp only [mul_smul]
  rw [eq_inv_smul_iff, eq_inv_smul_iff]

theorem cosetPlace_eq (r s : ZF K ι) :
    a.cosetPlace x r = a.cosetPlace x s ↔
    ∃ (d : x.DF ι) (z : ZF K ι'), d.1 * r = s * a.map z := by
  rw [cosetPlace, cosetPlace, PlacePt.place_eq_place]
  simp only [smul_cosetPt_eq]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨⟨_, hz⟩, z, inv_mul_cancel_right _ _⟩
  · rintro ⟨d, z, hz⟩; exact ⟨z, by rw [← hz, mul_inv_cancel_right]; exact d.2⟩

end OAI.NumberTheory.Langlands.MotionArc
