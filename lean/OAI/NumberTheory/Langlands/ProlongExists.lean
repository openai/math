module

public import OAI.NumberTheory.Langlands.Prolong
public import OAI.NumberTheory.Langlands.PlacesGalois

import OAI.NumberTheory.Langlands.LocalClosureEmbeddings
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-! Existence of prolongations. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

namespace PlacePt

theorem exists_abv {L : Type} [NontriviallyNormedField L] [LocalFld L]
    (f : AlgClosure ℚ →+* AlgClosure L) :
    ∃ x : PlacePt K, ∀ r, x.abv r = ‖f r‖ := by
  classical
  let E (s : Finset (AlgClosure ℚ)) := IntermediateField.adjoin ℚ (s : Set (AlgClosure ℚ))
  let A (s : Finset (AlgClosure ℚ)) :=
    {x : PlacePt K | ∀ r : E s, x.abv r = ‖f r‖}
  have hA (s) : (A s).Nonempty ∧ IsCompact (A s) := by
    have : FiniteDimensional ℚ (E s) :=
      IntermediateField.finiteDimensional_adjoin (fun r _ => Algebra.IsIntegral.isIntegral r)
    have := NumberField.of_module_finite ℚ (E s)
    let i := (E s).val.toRingHom
    let ι := ClosureHom.ofEmb (algebraMap ℚ (E s)) i (E s).val.commutes
    obtain ⟨v, g, hg, h⟩ := exists_extend_bar (f.comp i)
    have hv (r) : v.abv r = ‖f (i r)‖ :=
      (v.norm_algebraMap r).symm.trans
        ((hg.norm_map_of_map_zero (map_zero g) _).symm.trans (congrArg norm (h r)))
    have hx (x : PlacePt K) (r : E s) : x.abv r = (x.place ι).abv r := by
      change x.abv (i r) = _
      rw [← show ι.emb ι.finite = i from ClosureHom.ofEmb_emb .., abv_emb]
    have : A s = placeFiber K ι v := by
      ext x
      change (∀ r : E s, x.abv r = ‖f (i r)‖) ↔ x.place ι = v
      simp only [hx, ← hv]
      exact ⟨fun e => Place.ext e, fun e r => by rw [e]⟩
    rw [this]
    exact ⟨nonempty_placeFiber .., isCompact_placeFiber ..⟩
  have hmono : Antitone A := by
    intro s t h x hx r
    have he : E s ≤ E t := IntermediateField.adjoin.mono _ _ _ h
    exact hx ⟨r, he r.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
    hmono.directed_ge (fun s => (hA s).1) (fun s => (hA s).2) (fun s => (hA s).2.isClosed)
  exact ⟨x, fun r => Set.mem_iInter.mp hx {r}
    ⟨r, IntermediateField.subset_adjoin ℚ _ (by simp)⟩⟩

end PlacePt

namespace Prolong

variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (v : Place F)

theorem exists_loc (l : ClosureHom F v.Comp) (hl : l.base = algebraMap F v.Comp) :
    ∃ P : Prolong K ι v, P.loc = l := by
  obtain ⟨x, hx⟩ := PlacePt.exists_abv K (l.bar.comp ι.bar)
  refine ⟨⟨x, Place.ext (fun r => ?_), l, hl, hx⟩, rfl⟩
  rw [← x.abv_emb, hx, RingHom.comp_apply, ClosureHom.bar_emb, l.commutes,
    hl, norm_algebraMap'', v.norm_algebraMap]

lemma exists_std :
    ∃ x : PlacePt K, x.place ι = v ∧ ∀ r, x.abv r = ‖v.loc.bar (ι.bar r)‖ := by
  obtain ⟨P, h⟩ := exists_loc K ι v v.loc v.loc_base
  exact ⟨P.pt, P.place, fun _ => by rw [P.abv, h]⟩

/-- Standard choice of prolongation, using `v.loc`. -/
@[expose] def std : Prolong K ι v :=
  let h := exists_std K ι v
  ⟨h.choose, h.choose_spec.1, v.loc, v.loc_base, h.choose_spec.2⟩

@[simp] theorem std_loc : (std K ι v).loc = v.loc := rfl

instance : Nonempty (Prolong K ι v) := ⟨std K ι v⟩

variable {K}

theorem exists_pt (x : PlacePt K) (h : x.place ι = v) :
    ∃ P : Prolong K ι v, P.pt = x := by
  let Q := std K ι v
  obtain ⟨z, hz⟩ := (PlacePt.place_eq_place ..).mp (h.trans Q.place.symm)
  let l := Q.loc.comp (.auto (ZF.gal K ι z))
  refine ⟨⟨x, h, l, rfl, fun r => ?_⟩, rfl⟩
  have e := (x.abv_smul (ZF.subtype K ι z) r).symm
  rw [hz, Q.abv, ← ZF.galMap_gal, ι.bar_galMap] at e
  exact e

end Prolong

end OAI.NumberTheory.Langlands
