module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Transcendence.RingSh.SchemeModules
public import OAI.NumberTheory.Transcendence.ModSh.TensorOperations
import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.QC.Comparison

/-!
# Realizing `X.Line` as mathlib invertible sheaves

We collect bridges here, as a convenience for checking statement meaning.
`realize` associates a mathlib `X.Modules` object (sheaf of modules for the
structure sheaf) to the line bundle model `X.Line`. In particular:

* The modules realizable this way, up to isomorphism, are exactly the
  invertible sheaves (*i.e.*, locally isomorphic to the unit).
* The notion of isomorphism is the expected one.
* Pullback/product correspond to pullback/tensor.
* Raw regular sections correspond to global sections; evaluation at each
  point corresponds to taking the germ.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry.Line

variable {X Y : Scheme.{0}}

/-- Realization in mathlib sheaves of modules. -/
def realize (L : X.Line) : X.Modules := X.modFunctor.obj L.toMod

def realizeOne : realize (1 : X.Line) ≅ .unit X.ringCatSheaf :=
  X.modUnitIso

lemma isomorphic_iff {L M : X.Line} : L.Isomorphic M ↔ Nonempty (realize L ≅ realize M) := by
  rw [LineBundle.isomorphic_iff_equiv]
  constructor
  · rintro ⟨e⟩
    exact ⟨X.modFunctor.mapIso e.toIso⟩
  · rintro ⟨e⟩
    let i : L.toMod ≅ M.toMod := X.modEquivalence.fullyFaithfulFunctor.preimageIso e
    exact ⟨ModSh.Equiv.ofBijective i.hom ((ModSh.isIso_iff_bijective _).mp i.isIso_hom)⟩

private lemma freeOn_iff {M : ModSh.{0, 0, 0} X.𝒪} {F : X.Modules}
    (i : X.modFunctor.obj M ≅ F) (U : X.Opens) :
    M.FreeOn U Unit ↔ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  rw [QC.Bridge.freeOn_iso_iff]
  obtain ⟨e⟩ := (QC.Bridge.freeOn_iso_iff U Unit).mp (X.𝒪.freeOn_self U)
  let E := X.ringRealization.overEquivalence U
  let s := E.functor.mapIso e ≪≫ X.ringRealization.overUnitIso U
  let t := QC.Bridge.onIso X.ringRealization i U
  constructor
  · rintro ⟨f⟩
    exact ⟨t.symm ≪≫ E.functor.mapIso f.symm ≪≫ s⟩
  · rintro ⟨f⟩
    exact ⟨E.fullyFaithfulFunctor.preimageIso (s ≪≫ f.symm ≪≫ t.symm)⟩

/-- Realizable up to isomorphism iff locally isomorphic to the structure sheaf.
The opens live in the usual Zariski site (`over U` is restriction to the site
of opens over `U`). -/
theorem exists_iff (F : X.Modules) :
    (∃ L : X.Line, Nonempty (realize L ≅ F)) ↔
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over F U ≅ .unit _) := by
  constructor
  · rintro ⟨L, ⟨i⟩⟩ x
    obtain ⟨V, hx, h⟩ := LineBundle.freeAt L x
    obtain ⟨U, hle, ho, hx⟩ := mem_nhds_iff.mp hx
    exact ⟨⟨U, ho⟩, hx, (freeOn_iff i _).mp (h.mono hle)⟩
  · intro h
    let M := X.modEquivalence.inverse.obj F
    let i : X.modFunctor.obj M ≅ F := X.modEquivalence.counitIso.app F
    have hM (x : X) : M.FreeAt x Unit := by
      obtain ⟨U, hx, e⟩ := h x
      exact ⟨U, U.isOpen.mem_nhds hx, (freeOn_iff i U).mpr e⟩
    obtain ⟨L, ⟨e⟩⟩ := ModSh.exists_lineBundle_iff.mpr hM
    exact ⟨L, ⟨X.modFunctor.mapIso e.toIso ≪≫ i⟩⟩

/-- Pullback. -/
theorem realize_pull (L : Y.Line) (f : X ⟶ Y) :
    Nonempty ((Scheme.Modules.pullback f).obj (realize L) ≅ realize (f.lineMap L)) := by
  let g : ModSh.Map f.map𝒪 L.toMod (f.lineMap L).toMod := f.map𝒪.mapLine L
  have := g.isIso_schemePullArrow.mpr (f.map𝒪.isBC_mapLine L)
  let e := asIso g.schemePullArrow
  exact ⟨e⟩

theorem realize_mul (L M : X.Line) :
    Nonempty (realize (L*M) ≅ X.modFunctor.obj (L.toMod.tensor M.toMod)) :=
  ⟨X.modFunctor.mapIso (M.toMod.tensorTwist L).toIso.symm⟩

variable (L : X.Line)

/-- The model uses stalkwise framings. -/
def stalk (x : X) : (realize L).presheaf.stalk x ≃ₗ[X.Os x] X.Os x :=
  X.modStalk L.toMod x

/-- The raw regular sections are exactly global sections. -/
def sections : Γ(realize L, ⊤) ≃ {s : X.Raw // L.Reg s} :=
  (X.modSec L.toMod _).toEquiv.trans
    { toFun := fun t => ⟨fun x => t x ⟨trivial⟩, fun x => by
        have : L.toMod.sheets.RegOn (⊤ : X.Opens) (fun x => t x ⟨trivial⟩) :=
          Sheets.regOn_iff_good.mpr t.good
        exact this (x := x) trivial⟩
      invFun := fun s => L.toMod.sheets.mkSec (fun x _ => s.1 x)
        (Sheets.regOn_iff_good.mp (fun x _ => s.2 x))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Evaluation is taking germs. -/
theorem sections_apply (s : Γ(realize L, ⊤)) (x : X) :
    (sections L s).val x = stalk L x ((realize L).presheaf.germ ⊤ x trivial s) :=
  (X.modStalk_germ L.toMod ⊤ x trivial s).symm

end OAI.NumberTheory.Vojta.Geometry.Line
