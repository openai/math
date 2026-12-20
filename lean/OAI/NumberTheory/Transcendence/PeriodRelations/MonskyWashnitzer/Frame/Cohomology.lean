module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Differentials
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.StructureSheaf
public import OAI.NumberTheory.Transcendence.Geo.Log.Pairing

/-!
# Enhanced de Rham cohomology of schemes

The presheaf of complexes `Frame.D`. Sections of the structure sheaf
are first enhanced (weak completion etc., depending on the mode);
we put the `Frame.diff` theory on the stalks by passing to the colimit,
and take the de Rham complex and its derived sections.

We offer strict functoriality also across different frames (`Compatible`).
`c.Dmap` for such maps, `c.Dchange` (change frame only), `c.Dbase`
(including base change). `DTracks φ f`: the cochain map φ is a
pullback of the prescribed form over the scheme map f. Composition and
uniqueness help compare chains of such maps.

As in `Geo.N`, scalars needn't be definally the canonical ones in the
corner case K = ℤ.

Performance layers. By default `D` and its key operations are
irreducible; use the high-level API (e.g. `DTracks`). For expansion
into the total theory or sheaves:

    attribute [local semireducible] D Dscalar Dcup Done Dconst Compatible.Dmap
    attribute [local implicit_reducible] D Dscalar

    -- If using the total theory without looking inside Godement,
    -- consider
    attribute [local irreducible] DiffSpace.derived ...

    -- If crossing into sheaves or Godement, consider instead
    attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Frame

open CategoryTheory Opposite AlgebraicGeometry Prelog

variable {O O' O'' K K' K'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
  [CommRing K] [CommRing K'] [CommRing K'']
  (F : Frame O K) {G : Frame O' K'} {H : Frame O'' K''}
  {σ : O →+* O'} {μ : K →+* K'} {σ' : O' →+* O''} {μ' : K' →+* K''}
  (X : SchFT O) {Y : SchFT O'} {Z : SchFT O''}

variable {U : X.X.Opens}

/-! ## Sheaf of forms -/

def scalarSections : K →+* (F.ring X).Sections where
  toFun k := (F.ring X).sheets.mkGlobal (F.constRaw X k)
    (Sheets.global_iff_regAt.mpr (F.regAt_constRaw X k))
  map_zero' := by ext x; exact congrFun (map_zero (F.constRaw X)) x
  map_one' := by ext x; exact congrFun (map_one (F.constRaw X)) x
  map_add' _ _ := by ext x; exact congrFun (map_add (F.constRaw X) _ _) x
  map_mul' _ _ := by ext x; exact congrFun (map_mul (F.constRaw X) _ _) x

def diffStalk (x : X.X) : Diff (triv (F.stalk X x)) where
  const := Set.range fun k => F.constRaw X k x
  logConst _ := False
  chain n v t dv := ∃ (U : X.X.Opens) (hx : x ∈ U), ∃ u y du,
    (F.diff (structMap X U)).chain n u y du ∧ F.germ X U x hx u = v ∧
      F.germ X U x hx ∘ y = t ∧ F.germ X U x hx ∘ du = dv
  dd := by
    rintro _ _ _ _ ⟨U, hx, u, y, du, h, rfl, rfl, rfl⟩
    obtain ⟨g, s, e⟩ := (F.diff _).dd h
    exact ⟨fun i => F.germ X U x hx ∘ g i, fun i j => congrArg _ (s i j),
      fun i => ⟨U, hx, _, _, _, e i, rfl, rfl, rfl⟩⟩

@[simp] lemma dx_constRaw (k : K) (x : X.X) :
    (F.diffStalk X x).dx (F.constRaw X k x) = 0 :=
  Diff.dx_const _ ⟨k, rfl⟩

lemma chain_germ (x : X.X) (hx : x ∈ U) {n u y du}
    (h : (F.diff (structMap X U)).chain n u y du) :
    (F.diffStalk X x).chain n (F.germ X U x hx u)
      (F.germ X U x hx ∘ y) (F.germ X U x hx ∘ du) :=
  ⟨U, hx, u, y, du, h, rfl, rfl, rfl⟩

lemma allows_germ (x : X.X) (hx : x ∈ U) :
    (F.diff (structMap X U)).Allows (F.diffStalk X x) (trivHom _ (F.germ X U x hx)) :=
  .of_raw
    (by rintro _ ⟨k, rfl⟩; exact ⟨k, F.constRaw_apply ..⟩)
    (fun _ h => h) (fun _ _ _ _ => F.chain_germ X x hx)

lemma allows_stalk {B : Type} [CommRing B] {Q : Prelog B} {T : Diff Q}
    {x : X.X} {g : F.stalk X x →+* B}
    (h : ∀ (U : X.X.Opens) (hx : x ∈ U),
      (F.diff (structMap X U)).Allows T (trivHom _ (g.comp (F.germ X U x hx)))) :
    (F.diffStalk X x).Allows T (trivHom _ g) where
  const := by rintro _ ⟨k, rfl⟩; exact (h ⊤ trivial).const ⟨k, rfl⟩
  logConst := False.elim
  chain := by rintro _ _ _ _ ⟨U, x, _, _, _, e, rfl, rfl, rfl⟩; exact (h U x).chain e

@[implicit_reducible]
def diffSh : DiffSh (PrelogSh.triv (F.ring X)) where
  stalk := F.diffStalk X
  open_const := (DiffSh.over (PrelogSh.triv _) (F.scalarSections X)).open_const
  open_logConst := Sheets.open_false _
  chain_repr := by
    rintro x _ _ _ _ ⟨U, hx, u, y, du, h, rfl, rfl, rfl⟩
    exact ⟨U, ⟨hx⟩,
      (F.toSec X U u).app,
      (fun i => (F.toSec X U (y i)).app),
      (fun i => (F.toSec X U (du i)).app),
      (F.toSec X U u).good, (fun _ => Sheets.Hom.good _), (fun _ => Sheets.Hom.good _),
      rfl, fun _ => rfl, fun _ => rfl,
      fun z hz => F.chain_germ X z hz.down h⟩

@[implicit_reducible]
def space : DiffSpace :=
  ⟨_, (PrelogSh.triv _).bundle, F.diffSh X⟩

def spaceScalar : (F.space X).Scalar K :=
  ⟨F.scalarSections X, F.dx_constRaw X⟩

lemma space_ext {T : DiffSpace} {u v : T ⟶ F.space X}
    (h : u.arrow.base = v.arrow.base)
    (e : u.arrow.toMap.ring.rawMap = v.arrow.toMap.ring.rawMap) : u = v := by
  refine DiffSpace.hom_ext (PLRingSh.Arrow.raw_ext h (PLRing.Hom.ext e ?_))
  apply MonoidHom.ext; intro m
  rw [show m = 1 from rfl, map_one, map_one]

namespace Compatible

variable {F X} (c : F.Compatible G σ μ)
  (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ)

lemma allows_appLE (U : X.X.Opens) (V : Y.X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    (F.diff (structMap X U)).Allows (G.diff (structMap Y V))
      (trivHom _ (c.appLE f hf U V e)) :=
  c.allows_map ..

lemma allows_ringMap :
    (F.diffSh X).Allows (G.diffSh Y) (PrelogSh.trivMap _ (c.ringMap f hf)) := by
  intro y
  apply F.allows_stalk
  intro U hy
  have e : (c.ringMap f hf y).comp (F.germ X U (f y) hy) =
      (G.germ Y _ _ hy).comp (c.appLE f hf U _ le_rfl) :=
    RingHom.ext (c.ringMap_germ f hf y hy)
  rw [e]
  exact (G.allows_germ ..).comp (c.allows_appLE ..)

def spaceMap : G.space Y ⟶ F.space X :=
  ⟨(PrelogSh.trivMap _ (c.ringMap f hf)).bundle.arrow, c.allows_ringMap f hf⟩

lemma spaceMap_scalars :
    (F.spaceScalar X).Maps (G.spaceScalar Y) μ (c.spaceMap f hf) := by
  intro k; ext y
  exact c.ringMap_constRaw ..

lemma spaceMap_id {σ μ} (a : F.Compatible F σ μ)
    (h : 𝟙 X.X ≫ X.π = X.π ≫ Sp.map σ) :
    a.spaceMap (𝟙 X.X) h = 𝟙 (F.space X) :=
  F.space_ext X TopSite.map_id
    (congrArg RingSh.Map.rawMap (a.ringMap_id h))

lemma spaceMap_comp (d : G.Compatible H σ' μ')
    (g : Z.X ⟶ Y.X) (hg : g ≫ Y.π = Z.π ≫ Sp.map σ')
    {τ ν} (a : F.Compatible H τ ν)
    (h : (g ≫ f) ≫ X.π = Z.π ≫ Sp.map τ) :
    a.spaceMap (g ≫ f) h = d.spaceMap g hg ≫ c.spaceMap f hf :=
  F.space_ext X (TopSite.map_comp f.cts g.cts)
    (congrArg RingSh.Map.rawMap (c.ringMap_comp f hf d g hg a h))

end Compatible

lemma over_id {X Y : SchFT O} (f : Y ⟶ X) :
    f.hom ≫ X.π = Y.π ≫ Sp.map (.id _) := by rw [Sp.map_id, Category.comp_id, f.over]

section

attribute [local irreducible] space spaceScalar Compatible.spaceMap

variable {F X} in
lemma Compatible.spaceMap_congr (c : F.Compatible G σ μ)
    (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ)
    {τ ν} (a : F.Compatible G τ ν)
    (f' : Y.X ⟶ X.X) (hf' : f' ≫ X.π = Y.π ≫ Sp.map τ)
    (e : f = f') :
    c.spaceMap f hf = a.spaceMap f' hf' := by
  have t (g) (hg : g ≫ X.π = Y.π ≫ Sp.map τ) (eg : 𝟙 Y.X ≫ f = g) :
      c.spaceMap f hf = a.spaceMap g hg := by
    subst g
    rw [c.spaceMap_comp f hf (.id G) (𝟙 Y.X) (over_id (𝟙 Y)) a hg,
      Compatible.spaceMap_id, Category.id_comp]
  exact t _ _ ((Category.id_comp _).trans e)

@[implicit_reducible]
def spaces : SchFT O ⥤ DiffSpace where
  obj := F.space
  map f := (Compatible.id F).spaceMap f.hom (over_id f)
  map_id _ := Compatible.spaceMap_id ..
  map_comp _ _ := Compatible.spaceMap_comp ..

def spaceScalars : DiffSpace.Scalars F.spaces K where
  app := F.spaceScalar
  natural f := (Compatible.id F).spaceMap_scalars f.hom (over_id f)

end

/-! ## The cochains -/

section

attribute [local irreducible] space spaceScalar Compatible.spaceMap
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  DiffSpace.cup DiffSpace.one DiffSpace.Scalar.unit

/-- Enhanced de Rham cochains. -/
@[implicit_reducible]
def D : (SchFT O)ᵒᵖ ⥤ Cx :=
  DiffSpace.derived.eval F.spaces

instance Dscalar : Cx.ScalarF K F.D :=
  DiffSpace.derived.scalars F.spaceScalars

def Dcup : Cx.PairingF F.D F.D F.D :=
  DiffSpace.cup.eval F.spaces

lemma Dcup_bilinear : F.Dcup.Bilinear K :=
  DiffSpace.cup.eval_bilinear F.spaceScalars

def Done : (F.D.obj (op X)).E 0 :=
  (F.space X).one

lemma Dcup_dga : (F.Dcup.app (op X)).DGA (F.Done X) :=
  (F.space X).cup_dga

def Dconst : Cx.single 0 K ⟶ₖ F.D.obj (op X) :=
  (F.spaceScalar X).unit

lemma Dconst_linear : (F.Dconst X).Linear K :=
  (F.spaceScalar X).unit_linear

lemma Dconst_one : (F.Dconst X).f 0 (Cx.single.mk 0 1) = F.Done X :=
  (F.spaceScalar X).unit_one

lemma Dconst_cup :
    (Cx.single.mul K).Maps (F.Dcup.app (op X)) (F.Dconst X) (F.Dconst X) (F.Dconst X) :=
  (F.spaceScalar X).cup_unit

namespace Compatible

variable {F X} (c : F.Compatible G σ μ)

/-- Functoriality across different frames. -/
def Dmap (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ) :
    F.D.obj (op X) ⟶ₖ G.D.obj (op Y) :=
  DiffSpace.derived.map (c.spaceMap f hf)

variable (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ)

lemma Dmap_semi : (c.Dmap f hf).Semilinear μ :=
  DiffSpace.derived.semi (c.spaceMap_scalars f hf)

lemma Dmap_cup :
    (F.Dcup.app (op X)).Maps (G.Dcup.app (op Y)) (c.Dmap f hf) (c.Dmap f hf) (c.Dmap f hf) :=
  DiffSpace.cup.naturality (c.spaceMap f hf)

lemma Dmap_one : (c.Dmap f hf).f 0 (F.Done X) = G.Done Y :=
  DiffSpace.map_one_obj (c.spaceMap f hf)

lemma Dmap_const :
    (c.Dmap f hf).comp (F.Dconst X) =
      (G.Dconst Y).comp (Cx.single.map 0 μ.toAddMonoidHom) :=
  (c.spaceMap_scalars f hf).unit

lemma Dmap_congr {τ ν} (a : F.Compatible G τ ν)
    (f' : Y.X ⟶ X.X) (hf' : f' ≫ X.π = Y.π ≫ Sp.map τ)
    (e : f = f') :
    c.Dmap f hf = a.Dmap f' hf' :=
  congrArg DiffSpace.derived.map (c.spaceMap_congr f hf a f' hf' e)

lemma Dmap_id {σ μ} (a : F.Compatible F σ μ)
    (h : 𝟙 X.X ≫ X.π = X.π ≫ Sp.map σ) :
    a.Dmap (𝟙 X.X) h = .id _ :=
  (congrArg DiffSpace.derived.map (a.spaceMap_id h)).trans DiffSpace.derived.map_id

lemma Dmap_comp (d : G.Compatible H σ' μ')
    (g : Z.X ⟶ Y.X) (hg : g ≫ Y.π = Z.π ≫ Sp.map σ')
    (h : (g ≫ f) ≫ X.π = Z.π ≫ Sp.map (σ'.comp σ)) :
    (d.comp c).Dmap (g ≫ f) h = (d.Dmap g hg).comp (c.Dmap f hf) :=
  (congrArg DiffSpace.derived.map
    (c.spaceMap_comp f hf d g hg (d.comp c) h)).trans (DiffSpace.derived.map_comp ..)

lemma id_Dmap {Y : SchFT O} (f : Y ⟶ X) :
    (Compatible.id F).Dmap f.hom (over_id f) = F.D.map f.op := rfl

end Compatible

end

section

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

lemma diffSh_isGE : (F.diffSh X).cdga.cx.IsGE 0 :=
  fun x => CDGA.isGE_zero _ (F.diffStalk X x).cdga_nonneg

lemma D_isGE : (F.D.obj (op X)).IsGE 0 :=
  (F.diffSh_isGE X).Rsections

end

attribute [irreducible] D Dscalar Dcup Done Dconst Compatible.Dmap

lemma D_map_one {X Y : SchFT O} (f : Y ⟶ X) :
    (F.D.map f.op).f 0 (F.Done X) = F.Done Y := by
  rw [← Compatible.id_Dmap]; exact Compatible.Dmap_one ..

lemma D_map_const {X Y : SchFT O} (f : Y ⟶ X) :
    (F.D.map f.op).comp (F.Dconst X) = F.Dconst Y := by
  rw [← Compatible.id_Dmap]; exact Compatible.Dmap_const ..

/-! ## Characterizing pullbacks -/

variable {F X}

def DTracks (φ : F.D.obj (op X) ⟶ₖ G.D.obj (op Y)) (f : Y.X ⟶ X.X) : Prop :=
  ∃ (σ : O →+* O') (μ : K →+* K') (c : F.Compatible G σ μ)
    (hf : f ≫ X.π = Y.π ≫ Sp.map σ), φ = c.Dmap f hf

lemma Compatible.Dmap_tracks (c : F.Compatible G σ μ)
    (f : Y.X ⟶ X.X) (hf : f ≫ X.π = Y.π ≫ Sp.map σ) :
    DTracks (c.Dmap f hf) f :=
  ⟨_, _, c, hf, rfl⟩

lemma D_tracks (F : Frame O K) {Y : SchFT O} (f : Y ⟶ X) :
    DTracks (F.D.map f.op) f.hom := by
  rw [← Compatible.id_Dmap]
  exact Compatible.Dmap_tracks ..

namespace DTracks

lemma id (F : Frame O K) (X : SchFT O) :
    DTracks (.id (F.D.obj (op X))) (𝟙 X.X) :=
  ⟨_, _, .id _, over_id (𝟙 X), (Compatible.Dmap_id ..).symm⟩

variable {φ φ' : F.D.obj (op X) ⟶ₖ G.D.obj (op Y)} {f f' : Y.X ⟶ X.X}

lemma congr (h : DTracks φ f) (h' : DTracks φ' f') (e : f = f') : φ = φ' := by
  obtain ⟨_, _, c, _, rfl⟩ := h
  obtain ⟨_, _, a, _, rfl⟩ := h'
  exact c.Dmap_congr _ _ a _ _ e

lemma unique (h : DTracks φ f) (h' : DTracks φ' f) : φ = φ' :=
  h.congr h' rfl

lemma comp {ψ : G.D.obj (op Y) ⟶ₖ H.D.obj (op Z)} {g : Z.X ⟶ Y.X}
    (k : DTracks ψ g) (h : DTracks φ f) :
    DTracks (ψ.comp φ) (g ≫ f) := by
  obtain ⟨σ, _, c, hf, rfl⟩ := h
  obtain ⟨τ, _, d, hg, rfl⟩ := k
  have e : (g ≫ f) ≫ X.π = Z.π ≫ Sp.map (τ.comp σ) := by
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, Sp.map_comp]
  exact ⟨_, _, d.comp c, e, (c.Dmap_comp f hf d g hg e).symm⟩

end DTracks

namespace Compatible

/-! ## Changing frame and base change -/

section

variable {G : Frame O K'} (c : F.Compatible G (.id _) μ)

/-- Change only the frame (e.g. pass to completion). -/
def Dchange : Cx.NatX F.D G.D where
  app X := c.Dmap _ (over_id (𝟙 X.unop))
  naturality f :=
    ((G.D_tracks f.unop).comp (c.Dmap_tracks ..)).congr
      ((c.Dmap_tracks ..).comp (F.D_tracks f.unop))
      ((Category.comp_id _).trans (Category.id_comp _).symm)

lemma Dchange_semi : c.Dchange.Semilinear μ :=
  fun _ => c.Dmap_semi _ _

lemma Dchange_cup : F.Dcup.Maps G.Dcup c.Dchange c.Dchange c.Dchange :=
  fun _ => c.Dmap_cup ..

lemma Dchange_app (X : SchFT O) :
    c.Dchange.app (op X) = c.Dmap (𝟙 X.X) (over_id (𝟙 X)) := rfl

lemma Dchange_tracks (X : SchFT O) : DTracks (c.Dchange.app (op X)) (𝟙 X.X) :=
  c.Dmap_tracks ..

end

attribute [local implicit_reducible] SFT.baseChangeFunctor
attribute [local instance] Cx.ScalarF.comp'

variable (c : F.Compatible G σ μ)

/-- Change frame and base. -/
def Dbase : Cx.NatX F.D ((SFT.baseChangeFunctor (Sp.map σ)).op ⋙ G.D) where
  app X := c.Dmap _ (X.unop.cart (Sp.map σ)).over
  naturality f :=
    ((G.D_tracks (SFT.Hom.baseChange f.unop (Sp.map σ))).comp (c.Dmap_tracks ..)).congr
      ((c.Dmap_tracks ..).comp (F.D_tracks f.unop))
      (SFT.comm_baseChange ..)

lemma Dbase_semi : c.Dbase.Semilinear μ :=
  fun _ => c.Dmap_semi _ _

lemma Dbase_cup :
    F.Dcup.Maps (G.Dcup.whisker (SFT.baseChangeFunctor (Sp.map σ)).op)
      c.Dbase c.Dbase c.Dbase :=
  fun _ => c.Dmap_cup ..

lemma Dbase_app (X : SchFT O) :
    c.Dbase.app (op X) = c.Dmap _ (X.cart (Sp.map σ)).over := rfl

lemma Dbase_tracks (X : SchFT O) :
    DTracks (c.Dbase.app (op X)) (X.cart (Sp.map σ)).hom :=
  c.Dmap_tracks ..

end Compatible

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Frame
