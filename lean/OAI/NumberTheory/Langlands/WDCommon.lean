module

public import OAI.NumberTheory.Langlands.CommonDefs
public import OAI.NumberTheory.Langlands.WDOps
import OAI.NumberTheory.Langlands.WD.MapReflection
import OAI.NumberTheory.Langlands.MapWeil
import OAI.NumberTheory.Langlands.WD.MapOps
import OAI.NumberTheory.Langlands.WDTate
import OAI.NumberTheory.Langlands.WD.Sums

/-!
# Common algebraic models: basic lemmas
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {k l m W : Type} [Field k] [Field l] [Field m] [CharZero k] [CharZero l] [CharZero m]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}
  {X X' : WD k W} {Y Y' : WD l W}

lemma SameWD.symm : SameWD ι ι' X Y → SameWD ι' ι Y X
  | ⟨M, h, h'⟩ => ⟨M, h', h⟩

lemma SameWD.congr (h : SameWD ι ι' X Y) (hX : X.Iso X') (hY : Y.Iso Y') :
    SameWD ι ι' X' Y' := by
  obtain ⟨M, h, h'⟩ := h
  exact ⟨M, h.trans hX, h'.trans hY⟩

lemma SameWD.transport (h : SameWD ι ι' X Y)
    {M : WD (AlgClosure ℚ) W} (hM : (M.map ι).Iso X) : (M.map ι').Iso Y := by
  obtain ⟨M', h, h'⟩ := h
  exact ((hM.trans h.symm).of_map.map ι').trans h'

lemma SameWD.trans {j : AlgClosure ℚ →+* m} {Z : WD m W}
    (h : SameWD ι ι' X Y) (h' : SameWD ι' j Y Z) : SameWD ι j X Z := by
  obtain ⟨M, h, hM⟩ := h
  exact ⟨M, h, h'.transport hM⟩

lemma SameWD.iso (h : SameWD ι ι' X Y)
    {κ : k →+* m} {κ' : l →+* m} (he : κ.comp ι = κ'.comp ι') :
    (X.map κ).Iso (Y.map κ') := by
  obtain ⟨M, h, h'⟩ := h
  refine (h.symm.map κ).trans ((M.map_map ..).trans ?_)
  rw [he]
  exact (M.map_map ..).symm.trans (h'.map κ')

lemma SameWD.transport_field (h : SameWD ι ι' X Y)
    {M : WD m W} {f : m →+* AlgClosure ℚ}
    (hM : (M.map (ι.comp f)).Iso X) : (M.map (ι'.comp f)).Iso Y :=
  (M.map_map ..).symm.trans (h.transport ((M.map_map ..).trans hM))

variable {E : IntermediateField ℚ (AlgClosure ℚ)}

lemma SameWD.rational (h : SameWD ι ι' X Y) : RationalWD ι E X → RationalWD ι' E Y
  | ⟨M, hM, hR⟩ => ⟨M, h.transport hM, hR⟩

lemma SameWD.defined (h : SameWD ι ι' X Y) : DefinedWD ι E X → DefinedWD ι' E Y
  | ⟨M, hM⟩ => ⟨M, h.transport_field hM⟩

lemma RationalWD.congr (h : RationalWD ι E X) (hi : X.Iso X') : RationalWD ι E X' := by
  obtain ⟨M, hM, hR⟩ := h
  exact ⟨M, hM.trans hi, hR⟩

lemma DefinedWD.congr (h : DefinedWD ι E X) (hi : X.Iso X') : DefinedWD ι E X' := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, hM.trans hi⟩

lemma rationalWD_iff :
    RationalWD ι E X ↔
      ∀ σ : AlgClosure ℚ ≃ₐ[E] AlgClosure ℚ,
        SameWD ι (ι.comp σ.toRingEquiv.toRingHom) X X := by
  constructor
  · rintro ⟨M, hM, hR⟩ σ
    exact ⟨M, hM, (M.map_map ..).symm.trans (((hR σ).map ι).trans hM)⟩
  · intro h
    obtain ⟨M, hM, -⟩ := h (.refl)
    refine ⟨M, hM, fun σ => ?_⟩
    exact ((M.map_map ..).trans (((h σ).transport hM).trans hM.symm)).of_map

lemma DefinedWD.rational (h : DefinedWD ι E X) : RationalWD ι E X := by
  obtain ⟨M, hM⟩ := h
  let f := algebraMap E (AlgClosure ℚ)
  refine ⟨M.map f, (M.map_map ..).trans hM, fun σ => (M.map_map ..).trans ?_⟩
  have he : σ.toRingEquiv.toRingHom.comp f = f := RingHom.ext fun x => σ.commutes x
  rw [he]

lemma SameWD.zero : SameWD ι ι' (0 : WD k W) 0 :=
  ⟨0, WD.map_zero_iso ι, WD.map_zero_iso ι'⟩

lemma SameWD.prod (h : SameWD ι ι' X Y) (h' : SameWD ι ι' X' Y') :
    SameWD ι ι' (X.prod X') (Y.prod Y') := by
  obtain ⟨M, hx, hy⟩ := h
  obtain ⟨N, hx', hy'⟩ := h'
  exact ⟨M.prod N, (M.map_prod_iso ..).trans (hx.prod hx'),
    (M.map_prod_iso ..).trans (hy.prod hy')⟩

lemma SameWD.tate (h : SameWD ι ι' X Y) (a : ℤ) :
    SameWD ι ι' (X.tate a) (Y.tate a) := by
  obtain ⟨M, hx, hy⟩ := h
  refine ⟨M.tate a, ?_, ?_⟩ <;> rw [WD.map_tate]
  · exact hx.tate a
  · exact hy.tate a

lemma DefinedWD.zero : DefinedWD ι E (0 : WD k W) := ⟨0, WD.map_zero_iso _⟩

lemma DefinedWD.prod (h : DefinedWD ι E X) (h' : DefinedWD ι E X') :
    DefinedWD ι E (X.prod X') := by
  obtain ⟨M, hx⟩ := h
  obtain ⟨N, hx'⟩ := h'
  exact ⟨M.prod N, (M.map_prod_iso ..).trans (hx.prod hx')⟩

end OAI.NumberTheory.Langlands
