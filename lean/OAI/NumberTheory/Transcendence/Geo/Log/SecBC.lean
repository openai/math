module

public import OAI.NumberTheory.Transcendence.Geo.Log.RingForms
public import OAI.NumberTheory.Transcendence.Geo.Log.Naive
public import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-!
# Section complex of de Rham forms: base change

For quasi-coherent forms, termwise base change under flat base change.
For ordinary forms we also specialize the section API to the `NΓ`
functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory DiffSpace

variable {K L : Type} [CommRing K] [CommRing L]
variable {S T U : LogSch} {X : LogFam S} {Y : LogFam T} {Z : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

/-- Scalars on sections. -/
abbrev secAction (X : LogFam S) (α : K →+* S.X.𝒪.Sections) : X.secCx.Scalar K :=
  sections.scalar (X.spaceScalar α)

def Map.sec (f : X.Map Y u) : Y.secCx.Hom X.secCx :=
  sections.map f.space

lemma Map.rawVal_sec (f : X.Map Y u) (i : ℤ) (x : Y.secCx.E i) :
    X.rawVal i (f.sec.f i x) = f.raw.f (Y.rawVal i x) := rfl

lemma Map.sec_id (X : LogFam S) : Map.sec (𝟙 X) = .id _ := by
  rw [Map.sec, Map.space_id, Theory.map_id]

lemma Map.sec_comp (g : Y.Map Z v) (f : X.Map Y u) :
    (g.comp f).sec = f.sec.comp g.sec := by
  rw [Map.sec, Map.space_comp, Theory.map_comp]
  rfl

lemma Map.sec_congr {u' : S ⟶ T} {f : X.Map Y u} {g : X.Map Y u'}
    (e : f.hom = g.hom) :
    f.sec = g.sec := congrArg sections.map (Map.space_congr e)

lemma Map.sec_semi (f : X.Map Y u) (σ : K →+* L)
    {α : K →+* T.X.𝒪.Sections} {β : L →+* S.X.𝒪.Sections}
    (e : ∀ k, u.mapSec (α k) = β (σ k)) :
    letI := Y.secAction α
    letI := X.secAction β
    f.sec.Semilinear σ :=
  sections.semi (f.spaceScalar_maps σ e)

lemma Map.IsBC.termBC_sec [CompactSpace Y.X] [QuasiSeparatedSpace Y.X]
    {f : X.Map Y u} (h : f.IsBC)
    {t : T.X ⟶ Sp K} {s : S.X ⟶ Sp L} {σ : K →+* L}
    (sq : IsPullback u.hom s t (Sp.map σ)) (flat : σ.Flat)
    (qc : ∀ i, (Y.diff.piece i).QC) :
    letI := Y.secAction t.spSections
    letI := X.secAction s.spSections
    f.sec.TermBC σ := by
  intro i
  have a := ModSh.Map.isBC_sections_flat (h.sq.paste_vert sq) (f.allows.pieceMap i)
    flat (qc i) (fun p => (h.omegaBC p).piece i)
  rw [Scheme.Hom.comp_spSections, Scheme.Hom.comp_spSections] at a
  exact a

lemma RingCoord.toSec_smul {B : Type} [CommRing B] {f : K →+* B}
    (c : X.RingCoord ⊤ f) (α : K →+* S.X.𝒪.Sections)
    (ha : ∀ k, c.coords (f k) = X.π.hom.rawMap (fun p => α k p ()))
    (i : ℤ) (k) (x : (rd f).cdga.Piece i) :
    letI := X.secAction α
    c.toSec.f i (f k • x) = k • c.toSec.f i x := by
  let := X.secAction α
  apply X.rawVal_injective
  rw [X.rawVal_smul α, c.rawVal_toSec, c.rawVal_toSec]
  rw [Diff.coe_smul, Diff.smul_def, map_mul, c.toRaw_of, ha]

lemma spCoord_toSec_smul {B : Type} [CommRing B] (f : K →+* B)
    (s : S.X ⟶ Sp K) (t : X.X ⟶ Sp B)
    (h : X.π.hom ≫ s = t ≫ Sp.map f)
    (i : ℤ) (k) (x : (rd f).cdga.Piece i) :
    letI := X.secAction s.spSections
    (X.spCoord f s t h).toSec.f i (f k • x) =
      k • (X.spCoord f s t h).toSec.f i x :=
  RingCoord.toSec_smul _ _ (fun a => by
    rw [X.coords_spCoord, ← t.spCoord_comp_map, ← h, Scheme.Hom.comp_spCoord]
    rfl) i k x

section

open LogSch

variable {Z : LogFam (units (Sp L))} {W : LogFam (units (Sp K))}
variable {w : units (Sp L) ⟶ units (Sp K)} (f : Z.Map W w)

lemma Map.globalAllows :
    (rd (Sp.adj W.π.hom)).Allows (rd (Sp.adj Z.π.hom))
      (Prelog.trivHom _ f.hom.hom.appTop.hom) := by
  have e : f.hom.hom ≫ W.π.hom = Z.π.hom ≫ Sp.map (Sp.pre w.hom) := by
    rw [f.w_hom, Sp.map_pre]
  refine rdAllows (Sp.pre w.hom) _ (RingHom.ext fun k => ?_)
  exact (DFunLike.congr_fun (congrArg (⇑Sp.adj) e) k).trans (Sp.adj_comp_map ..)

lemma Map.sec_global (i : ℤ) (x : (rd (Sp.adj W.π.hom)).cdga.Piece i) :
    f.sec.f i (W.globalCoord.toSec.f i x) =
      Z.globalCoord.toSec.f i (f.globalAllows.pieceMap i x) :=
  W.globalCoord.map_toSec Z.globalCoord f f.globalAllows
    (fun b => funext fun p => by
      rw [Scheme.Hom.rawMap_apply, W.globalCoord_coords, Z.globalCoord_coords]
      exact f.hom.hom.mapOs_germOs ⊤ p trivial b)
    i x

end

end OAI.NumberTheory.Transcendence.LogFam

namespace OAI.NumberTheory.Transcendence.Geo

open AlgebraicGeometry CategoryTheory Opposite LogSch LogFam

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

variable {K L : Type} [CommRing K] [CommRing L]
variable (X : SchFT K)

section
attribute [local irreducible] DiffSpace.sections space Map.space spaceScalar

/-- From ordinary forms of the global section ring into the section complex.
This is `RingCoord.toSec` for `LogFam.globalCoord`. -/
def toNΓ : (rd (Sp.adj X.π)).cdga.cx.Hom ((NΓ K).obj (op X)) :=
  ((ofSFT _).obj X).globalCoord.toSec

lemma toNΓ_bijective [IsAffine X.X] (i : ℤ) : Function.Bijective ((toNΓ X).f i) :=
  let : IsAffine ((ofSFT (Sp K)).obj X).X := show IsAffine X.X from inferInstance
  (((ofSFT _).obj X).affineModel_globalCoord (unitsMap_strict X.π)).toSec_bij i

lemma toNΓ_smul (i : ℤ) (k : K) (x : (rd (Sp.adj X.π)).cdga.Piece i) :
    (toNΓ X).f i (Sp.adj X.π k • x) = k • (toNΓ X).f i x :=
  spCoord_toSec_smul (X := (ofSFT _).obj X) (Sp.adj X.π) (𝟙 (Sp K)) _ _ _ _ _

end

lemma toNΓ_eval (i : ℤ) (x : (rd (Sp.adj X.π)).cdga.Piece i) (p : X.X) :
    ((toNΓ X).f i x).app p () =
      (((ofSFT _).obj X).globalCoord.allows p ⟨trivial⟩).pieceMap i x := rfl

attribute [local irreducible] DiffSpace.sections space Map.space spaceScalar
variable {X}

lemma map_toNΓ {Y : SchFT K} (f : Y ⟶ X) (i : ℤ)
    (x : (rd (Sp.adj X.π)).cdga.Piece i) :
    ((NΓ K).map f.op).f i ((toNΓ X).f i x) =
      (toNΓ Y).f i ((Map.globalAllows ((ofSFT _).map f)).pieceMap i x) :=
  Map.sec_global ((ofSFT _).map f) i x

lemma NΓbase_toNΓ (σ : K →+* L) (X : SchFT K) (i : ℤ)
    (x : (rd (Sp.adj X.π)).cdga.Piece i) :
    ((NΓbase σ).app (op X)).f i ((toNΓ X).f i x) =
      (toNΓ (X.baseChange (Sp.map σ))).f i
        (((naiveCart σ).app X).globalAllows.pieceMap i x) :=
  Map.sec_global ((naiveCart σ).app X) i x

variable {σ : K →+* L}

lemma NΓbase_termBC (h : σ.Flat) (X : SchFT K) :
    ((NΓbase σ).app (op X)).TermBC σ :=
  let : CompactSpace ((ofSFT (Sp K)).obj X).X :=
    show CompactSpace X.X from QuasiCompact.compactSpace_of_compactSpace X.π
  let : QuasiSeparatedSpace ((ofSFT (Sp K)).obj X).X :=
    show QuasiSeparatedSpace X.X from quasiSeparatedSpace_of_quasiSeparated X.π
  let : IsIso (𝟙 (Sp K)) := IsIso.id _
  let : IsIso (𝟙 (Sp L)) := IsIso.id _
  ((naiveCart_isBC σ).app X).termBC_sec (t := 𝟙 (Sp K)) (s := 𝟙 (Sp L))
    (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩)
    h (piece_qc (unitsMap_strict X.π))

lemma NΓbase_hbc (h : σ.Flat) : (NΓbase σ).HBC σ :=
  fun X => (NΓbase_termBC h X.unop).hbc h

end OAI.NumberTheory.Transcendence.Geo
