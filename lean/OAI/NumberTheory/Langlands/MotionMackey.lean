module

public import OAI.NumberTheory.Langlands.LocalArcExists
public import OAI.NumberTheory.Langlands.MotionArc.ArcProperties
public import OAI.NumberTheory.Langlands.MotionArc.CosetPlace
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey

import OAI.NumberTheory.Langlands.PlacePt.TransportLift

/-! Mackey condition for stabilizers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Langlands RepresentationTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
  {v : Place F} {w : Place E}

namespace LocalArc

variable {P : Prolong K ι v} {Q : Prolong K ι' w} (b : LocalArc P Q)
  (a : MotionArc K ι ι') (h : b.a.f.base = a.f.base)

/-- Double coset representative associated with a local arc lying over
the same field embedding. -/
def rep (h : b.a.f.base = a.f.base) : ZF K ι :=
  (1, a.ratio b.a h.symm)

theorem cosetPlace_rep : a.cosetPlace P.pt (b.rep a h) = w := by
  rw [MotionArc.cosetPlace, MotionArc.cosetPt, ← mul_smul, ← mul_inv_rev]
  have e : ZF.subtype K ι (b.rep a h) * (1, a.k) = (1, b.a.k) := by
    simp [rep]
  rw [e, show ((1, b.a.k) : TimeGroup K)⁻¹ = (1, b.a.k⁻¹) by simp]
  exact (PlacePt.place_eq_of_abv_eq
    (PlacePt.abv_transport (PlacePt.inv_mem_transport b.carries)) ι').trans Q.place

theorem rep_mul_map (z : ZF K ι') :
    b.rep a h * a.map z = b.a.map z * b.rep a h :=
  mul_inv_eq_iff_eq_mul.mp (a.ratio_map b.a h.symm z)

end LocalArc

/-- Mackey condition. Use any enumeration `w i` of places over `v`:
`hs` says it includes all places over `v` (there are no extraneous places
by existence of the local arcs). -/
theorem MotionArc.mackey (a : MotionArc K ι ι') (P : Prolong K ι v)
    {I : Type*} {w : I → Place E} (Q : ∀ i, Prolong K ι' (w i))
    (hi : Function.Injective w) (hs : ∀ u : Place E, u.restrict a.f.base = v → u ∈ Set.range w)
    (b : ∀ i, LocalArc P (Q i))
    (h : ∀ i, (b i).a.f.base = a.f.base) :
    MackeyCondition a.map.toMonoidHom P.D.subtypeₜ.toMonoidHom
      (fun i => (Q i).D.subtypeₜ.toMonoidHom) (fun i => (b i).map.toMonoidHom)
      (fun i => (b i).rep a (h i)) where
  comm i z := by
    change ((b i).map z : ZF K ι) * _ = _ * a.map z
    rw [LocalArc.rep_mul_map, LocalArc.coe_map]
  surj r := by
    obtain ⟨i, hi⟩ := hs _ ((a.cosetPlace_restrict P.pt r).trans P.place)
    exact ⟨i, (a.cosetPlace_eq ..).mp (((b i).cosetPlace_rep a (h i)).trans hi)⟩
  distinct {i j d z} e := hi (by
    calc
      w i = _ := ((b i).cosetPlace_rep a (h i)).symm
      _ = _ := (a.cosetPlace_eq ..).mpr ⟨d, z, e⟩
      _ = w j := (b j).cosetPlace_rep a (h j))
  stabilizer {i d z} e := by
    have he : (d : ZF K ι) = (b i).a.map z :=
      mul_right_cancel (e.trans ((b i).rep_mul_map a _ z))
    have hz : z ∈ (Q i).D :=
      ((b i).map_mem_iff z).mp (he ▸ d.2)
    exact ⟨⟨z, hz⟩, Subtype.ext (((b i).coe_map _).trans he.symm), rfl⟩

end OAI.NumberTheory.Langlands
