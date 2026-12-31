module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SliceModel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetBundle
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Sheet slices
-/

@[expose] public section

noncomputable section

/-! ## Constant and varying sheets -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

variable {k : Type} [CommRing k] {D : Display k} {S : Type}
variable (P : Sheet D S)

abbrev site := P.slices.site
abbrev down := P.slices.proj

variable {P}
abbrev leaf (X : (site P).Test) := (P.slices.label X).down.val
theorem leaf_locally (X : (site P).Test) : IsLocallyConstant (leaf X) :=
  (P.slices.label X).down.property

theorem carried {X Y : (site P).Test} (f : X ⟶ Y) (x) :
    leaf X x = P.trans ((down P).map f) x (leaf Y (locMap f x)) :=
  (P.slices_matches ..).mp (P.slices.proj_matches f) x

abbrev arr {X Y : (site P).Test} (f : (down P).obj X ⟶ (down P).obj Y)
    (e : ∀ x, leaf X x = P.trans f x (leaf Y (locMap f x))) :
    X ⟶ Y :=
  P.slices.arr f ((P.slices_matches ..).mpr e)

variable (P)
abbrev cell (Y : D.Test) (i : S) : (site P).Test :=
  P.slices.test Y ⟨fun _ => i, .const _⟩

variable {P} {X : (site P).Test} {Y : D.Test}

/-- Can lift locally to a constant target sheet. -/
theorem cell_locally [IsSite D] (u : (down P).obj X ⟶ Y) :
    Locally X fun Z f => ∃ i, ∃ g : Z ⟶ cell P Y i, (down P).map g = (down P).map f ≫ u := by
  have : IsLocallyConstant (fun x => (P.trans u x)⁻¹ (leaf X x)) :=
    ((locallyDiscrete (P.trans u).continuous).prodMk (leaf_locally X)).comp (fun p => p.1⁻¹ p.2)
  refine (locally_const (X := X) this).mono ?_
  rintro Z f ⟨i,h⟩
  refine ⟨i,arr ((down P).map f ≫ u) (fun z => ?_),rfl⟩
  rw [carried f,P.trans_comp]
  change _ = P.trans ((down P).map f) z (P.trans u _ i)
  rw [← h z]
  simp

variable {E : Display k} {T : Type} {Q : Sheet E T} {F : DisplayMap D E}

/-- Over an arrow of stages. -/
abbrev raise (v : SheetMap P (Q.pull F)) : DisplayMap (site P) (site Q) :=
  Q.slices.lift ((down P).comp F)
    (fun X => ⟨fun x => v.val ((down P).obj X) x (leaf X x),
      ((v.locally _).prodMk (leaf_locally X)).comp (fun p => p.1 p.2)⟩)
    (fun f => (Q.slices_matches ..).mpr fun x => by
      change v.val _ _ (leaf _ _) = _
      rw [carried f,v.natural,locMap_map,locMap_map]
      rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

/-! ## Bundle on the slices -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary

open CategoryTheory Sites

variable {k : Type} [Field k] {D : Display k} {S : Type}
variable {P : Sheet D S}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The bundle, in these frames, on the slice site. -/
abbrev onSite (B : SheetBundle P ι) : TransLaw (site P) (FrameGL ι) where
  trans {X Y} f := ⟨fun x => B.mat ((down P).map f) x (leaf Y (locMap f x)),
    continuous_read (B.mat ((down P).map f)).continuous
      ((leaf_locally Y).comp_continuous (locMap f).continuous)⟩
  trans_id X x := B.mat_id ((down P).obj X) x _
  trans_comp f g x := by
    simp only [ContinuousMap.coe_mk, DisplayMap.map_comp, B.mat_comp, locMap_map,
      locMap_comp, ContinuousMap.comp_apply]
    rw [carried g]

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Apiary
