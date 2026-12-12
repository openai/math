module

public import OAI.NumberTheory.Transcendence.Deep.Integral.TraySh
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ValBase

/-!
# Valuation-site period trays

We work on the valuation site of an arbitrary pair `X`, with the sole
assumption `PM.ValOK p X`: probing valuation pairs have p nonzero,
as will hold with p invertible on `X.left`.

`PM.vTray p s n X` is our period tray on this site. At a point with
small valuation ring V, its ring is

    PD p V s.len n

with length from `s` and modulus p^n. Its differential complex is pure
degree zero. We emphasize the tray structure: this is the target of
integral period evaluation, and the log, PD, and filtration are needed
for its role.

It is cartesian as X varies; the map on stalks is the identity. Thus we
have also `PM.vCoeffs` on any diagram `G` of pairs
satisfying `PM.Admissible` (`ValOK` objectwise). These are also
functorial (`pull`), with anchor, transition and Frobenius maps.

Given a base ring R for this G (`ValBase`), if R is a Fontaine
base we also get a tray of constants `PM.cTray` with the same
indices and ring `PD p R ...`. Then `PM.constMap` maps it to
`PM.vCoeffs`, across sites (e.g. from étale sites), also naturally
in all data.

See also `Integral/TraySh` (including performance tip).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.PM

/-! ## The condition on p -/

variable (p : ℕ) (s : Cut) (n : ℕ) {X Y Z : PairScheme}

class ValOK (p : ℕ) (X : PairScheme) : Prop where
  ne : ∀ q : ValPoint X, (p : q.idx.K) ≠ 0

lemma ValOK.pull (f : X ⟶ Y) [ValOK p Y] : ValOK p X :=
  ⟨fun q => ValOK.ne (q.push f)⟩

lemma ValOK.of_base {R : Type} [CommRing R] (f : X.left ⟶ Sp R) (hp : IsUnit (p : R)) :
    ValOK p X where
  ne q := by
    have := hp.map (q.idx.large.subtype.comp (f.pt q.largePt).toRingHom)
    rw [map_natCast] at this
    exact this.ne_zero

variable [Fact p.Prime]

lemma ValOK.of_field {K : Type} [Field K] [CharZero K] (f : X.left ⟶ Sp K) : ValOK p X :=
  .of_base p f (isUnit_iff_ne_zero.mpr (NeZero.ne _))

instance {K : Type} [Field K] [CharZero K] (A : ValuationSubring K) : ValOK p (valBase A) :=
  .of_field p (𝟙 (Sp K))

instance [ValOK p X] (q : ValPoint X) : FontaineBase p q.idx.small :=
  fontaineBase_valuation _ (ValOK.ne q)

instance [ValOK p X] (q : ValPoint X) : FontaineBase p ((ValSite.small X).stalk q) :=
  fontaineBase_valuation q.idx.small (ValOK.ne q)

/-- Shorthand input: the small-scale log ring. -/
@[implicit_reducible]
def input (X : PairScheme) := ValSite.scalePL X .small

-- Shortcut: in the following expression TC lookup can see the underlying
-- RingSh projection at discr-tree lookup but not unify with that projection.
instance (priority := 50) (q : ValPoint X) : CommRing ((input X).stalk q).A :=
  ((input X).stalk q).ring

instance [ValOK p X] (q : ValPoint X) : FontaineBase p ((input X).stalk q).A :=
  fontaineBase_valuation q.idx.small (ValOK.ne q)

instance (q : ValPoint X) : PMRoots p ((input X).stalk q).log :=
  (aic_val q.idx.small).pmRoots (q.idx.includeLarge .small) (fun _ _ e =>
    Subtype.ext (congrArg (fun z : q.idx.large => z.val) e))

/-! ## Valuation period sheaf -/

variable (X) in
/-- The period tray on the valuation site. -/
@[implicit_reducible]
def vTray [ValOK p X] : TraySh (ValSite X) :=
  sh p (input X) s n

section Maps
attribute [local irreducible] tray
attribute [local implicit_reducible] Geom.id Geom.comp

variable [ValOK p X] [ValOK p Y] [ValOK p Z]

lemma vTray_stalk (q) : (vTray p s n X).stalk q = tray p ((input X).stalk q) s n := rfl

variable (X) in
def vAnchor : (input X).Hom (vTray p s n X).res :=
  anchorSh p (input X) s n

lemma vAnchor_stalk (q) : (vAnchor p s n X).stalk q = anchor p ((input X).stalk q) s n := rfl

section

variable (f : X ⟶ Y)

/-- Cartesian functoriality. Identity on stalks. -/
def move : TraySh.Map (ValSite.map f) (vTray p s n Y) (vTray p s n X) :=
  anchoredMap (P := input Y) (fun _ => .id _)
    (((valPL .small).move f).post (vAnchor p s n X))
    (fun q => by rw [Tray.Hom.id_res]; rfl)

lemma move_app (q) : (move p s n f).app q = .id ((vTray p s n X).stalk q) := rfl

lemma move_isIso : (move p s n f).IsIso := fun _ => Tray.Hom.id_isIso

lemma move_anchor : (move p s n f).res.pre (vAnchor p s n Y) =
    ((valPL .small).move f).post (vAnchor p s n X) :=
  by unfold move; exact anchoredMap_anchor ..

lemma move_id : (move p s n (𝟙 X)).arrow = .id _ :=
  TraySh.Arrow.ext (ValSite.map_id X) (fun _ => by rfl)

lemma move_comp (g : Y ⟶ Z) :
    (move p s n (f ≫ g)).arrow = (move p s n f).arrow.comp (move p s n g).arrow :=
  TraySh.Arrow.ext (ValSite.map_comp f g) (fun _ => by rfl)

end

/-! ## Diagram package -/

variable {I J : Type*} [Category* I] [Category* J]

abbrev Admissible (p : ℕ) (G : J ⥤ PairScheme) := ∀ j, ValOK p (G.obj j)

variable (G : J ⥤ PairScheme) [Admissible p G]

/-- Period coefficients on valuation sites. -/
@[implicit_reducible]
def vCoeffs : TrayCoeffs (valSites.pre G) where
  obj i := vTray p s n (G.obj i)
  move f := move p s n (G.map f)
  move_id i := (congrArg (fun f => (move p s n f).arrow) (G.map_id i)).trans (move_id ..)
  move_comp f g := (congrArg (fun h => (move p s n h).arrow) (G.map_comp f g)).trans
    (move_comp ..)

lemma vCoeffs_obj (i) : (vCoeffs p s n G).obj i = vTray p s n (G.obj i) := rfl

lemma vCoeffs_move {i j} (f : i ⟶ j) :
    (vCoeffs p s n G).move f = move p s n (G.map f) := rfl

lemma vCoeffs_at : (vCoeffs p s n G).At s.len :=
  fun i => sh_at p (input (G.obj i)) s n

lemma vCoeffs_safe (L) : (vCoeffs p s n G).Safe L :=
  fun i => sh_safe p (input (G.obj i)) s n L

omit [Fact p.Prime] in
instance (F : I ⥤ J) (i : I) : ValOK p ((F ⋙ G).obj i) :=
  inferInstanceAs (ValOK p (G.obj (F.obj i)))

lemma reindex_vCoeffs (F : I ⥤ J) :
    (vCoeffs p s n G).reindex F = vCoeffs p s n (F ⋙ G) := rfl

variable {G} {H D : J ⥤ PairScheme} [Admissible p H] [Admissible p D]

/-- Changing the diagram. -/
def pull (η : G ⟶ H) :
    TrayCoeffs.Map (valSites.preMap η) (vCoeffs p s n H) (vCoeffs p s n G) where
  app i := move p s n (η.app i)
  naturality f := ((move_comp p s n (G.map f) (η.app _)).symm.trans
    (congrArg (fun h => (move p s n h).arrow) (η.naturality f))).trans (move_comp ..)

lemma pull_app (η : G ⟶ H) (i) :
    (pull p s n η).app i = move p s n (η.app i) := rfl

lemma pull_isIso (η : G ⟶ H) : (pull p s n η).IsIso :=
  fun i => move_isIso p s n (η.app i)

lemma pull_id : (pull p s n (𝟙 G)).arrow = .id _ :=
  TrayCoeffs.Arrow.ext (funext fun i => move_id (X := G.obj i) p s n)

lemma pull_comp (η : G ⟶ H) (ε : H ⟶ D) :
    (pull p s n (η ≫ ε)).arrow = (pull p s n η).arrow.comp (pull p s n ε).arrow :=
  TrayCoeffs.Arrow.ext (funext fun i => move_comp p s n (η.app i) (ε.app i))

lemma pull_whiskerLeft (F : I ⥤ J) (η : G ⟶ H) :
    pull p s n (Functor.whiskerLeft F η) = (pull p s n η).reindex F := rfl

variable (G)

lemma pull_whiskerRight {F F' : I ⥤ J} (η : F ⟶ F') :
    pull p s n (Functor.whiskerRight η G) = (vCoeffs p s n G).preMap η := rfl

/-- The valuation anchor, on a diagram. -/
def anchorMap : ((valPL .small).reindex G).Hom (vCoeffs p s n G).res :=
  PLRingCoeffs.vertical (fun i => vAnchor p s n (G.obj i)) (fun f q =>
    congrArg (·.stalk q) (move_anchor p s n (G.map f)))

lemma anchorMap_app (i) : (anchorMap p s n G).app i = vAnchor p s n (G.obj i) := rfl

lemma reindex_anchorMap (F : I ⥤ J) :
    (anchorMap p s n G).reindex F = anchorMap p s n (F ⋙ G) := rfl

variable {G} in
lemma pull_anchorMap (η : G ⟶ H) :
    (pull p s n η).res.pre (anchorMap p s n H) =
      ((valPL .small).preMap η).post (anchorMap p s n G) :=
  PLRingCoeffs.Map.ext (funext fun i => move_anchor p s n (η.app i))

/-! ## Transitions and Frobenius -/

section
variable {s n} {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n)

def lowerMap : (vCoeffs p s n G).Hom (vCoeffs p t m G) :=
  TrayCoeffs.vertical (fun i => lowerSh p (input (G.obj i)) k h) (fun _ _ => rfl)

lemma lowerMap_app (i) : (lowerMap p G k h).app i = lowerSh p (input (G.obj i)) k h := rfl

lemma reindex_lowerMap (F : I ⥤ J) :
    (lowerMap p G k h).reindex F = lowerMap p (F ⋙ G) k h := rfl

lemma lowerMap_anchor :
    (lowerMap p G k h).res.pre (anchorMap p s n G) = anchorMap p t m G :=
  PLRingCoeffs.Map.ext (funext fun i => lowerSh_anchor p (input (G.obj i)) k h)

variable {G} in
lemma lowerMap_pull (η : G ⟶ H) :
    (pull p s n η).post (lowerMap p G k h) =
      (pull p t m η).pre (lowerMap p H k h) := rfl

lemma lowerMap_lowerMap {r : Cut} {d : ℕ} (k' : r ≤ t) (h' : d ≤ m) :
    (lowerMap p G k h).post (lowerMap p G k' h') =
      lowerMap p G (k'.trans k) (h'.trans h) :=
  TrayCoeffs.Map.ext (funext fun i => lowerSh_lowerSh p (input (G.obj i)) k h k' h')

end

lemma lowerMap_self : lowerMap p G (le_refl s) (le_refl n) = .id _ :=
  TrayCoeffs.Map.ext (funext fun i => lowerSh_self p (input (G.obj i)) s n)

def φMap : (vCoeffs p .coarse n G).Hom (vCoeffs p .coarse n G) :=
  TrayCoeffs.vertical (fun i => φSh p (input (G.obj i)) n) (fun _ _ => rfl)

lemma φMap_app (i) : (φMap p n G).app i = φSh p (input (G.obj i)) n := rfl

lemma φMap_res_app (i) : (φMap p n G).res.app i = powerSh p (input (G.obj i)) n :=
  φSh_res p (input (G.obj i)) n

lemma reindex_φMap (F : I ⥤ J) : (φMap p n G).reindex F = φMap p n (F ⋙ G) := rfl

variable {n G} in
lemma φMap_natural {m : ℕ} {g : (valSites.pre G).Map (valSites.pre H)}
    (u : TrayCoeffs.Map g (vCoeffs p .coarse n H) (vCoeffs p .coarse m G)) :
    u.post (φMap p m G) = u.pre (φMap p n H) :=
  TrayCoeffs.Map.ext (funext fun i =>
    φSh_natural (P := input (H.obj i)) (Q := input (G.obj i)) p (n := n) (m := m) (u.app i))

/-! ## Constants

For any Fontaine base R, take the period tray on R with trivial prelog.
Given G over R, this constant tray then maps into valuation-site period
trays, even if the constant source lives on other sites.
-/

variable (R : Type) [CommRing R]

abbrev trivialInput := (Prelog.triv R).bundle

variable [FontaineBase p R]

abbrev cTray := tray p (trivialInput R) s n

section Scalar

variable {s n R}
variable {Q : PLRing.{0,0}} [FontaineBase p Q.A] [PMRoots p Q.log]

variable (s n) in
/-- A specialization of `PM.map` for the constant bases. -/
def mapConst (f : R →+* Q.A) : (cTray p s n R).Hom (tray p Q s n) :=
  map p s n (Q := Q) (P := trivialInput R) (Prelog.trivHom Q.log f).bundle

end Scalar

variable {A : Type} [CommRing A] [FontaineBase p A]

variable {R} in
/-- Map of constant trays. -/
abbrev cMap (f : R →+* A) : (cTray p s n R).Hom (cTray p s n A) :=
  mapConst p s n (Q := trivialInput A) f

variable {s n} in
abbrev cLower {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (cTray p s n R).Hom (cTray p t m R) :=
  lower p _ k h

abbrev cφ : (cTray p .coarse n R).Hom (cTray p .coarse n R) :=
  φ p _ n

variable {R G}

local instance constStalkFontaineBase (S : Site) (q : S.pt) :
    FontaineBase p ((RingSh.const S R).stalk q) := inferInstanceAs (FontaineBase p R)

lemma mapConst_comp_cMap {Q : PLRing.{0,0}} [FontaineBase p Q.A] [PMRoots p Q.log]
    (f : R →+* A) (g : A →+* Q.A) :
    (mapConst p s n (Q := Q) g).comp (cMap p s n f) =
      mapConst p s n (Q := Q) (g.comp f) := by
  unfold cMap mapConst
  rw [← map_comp]
  rfl

lemma cMap_id : cMap p s n (.id R) = .id _ := map_id ..

section

variable {S : Site} (u : X.right ⟶ Sp R) (g : Geom (ValSite X) S)

open ValSite (smallConst)

def trivialMap :
    (PLRingSh.const S (trivialInput R)).Map (input X) g :=
  .ofStalk
    (fun q => (Prelog.trivHom ((input X).stalk q).log (smallConst u q)).bundle)
    (by
      change (g.pullSheets (.const S R)).Map _ _
      rw [Geom.pull_const]
      exact (smallConst u).good)
    (fun _ _ _ => (input X).log.sheets.good_one _)

def vConst : TraySh.Map g (.const S (cTray p s n R)) (vTray p s n X) :=
  constants p s n (trivialMap u g)

lemma vConst_app (q) :
    (vConst p s n u g).app q =
      mapConst p s n (Q := (input X).stalk q) (smallConst u q) := rfl

lemma vConst_anchor :
    (vConst p s n u g).res.pre (constAnchor S p s n (trivialInput R)) =
      (trivialMap u g).post (vAnchor p s n X) :=
  constants_anchor p s n (trivialMap u g)

lemma vConst_natural (f : X ⟶ Y)
    {T : Site} (v : Y.right ⟶ Sp A) (g' : Geom (ValSite Y) T)
    (σ : A →+* R) (h : Geom S T)
    (w : f.right ≫ v = u ≫ Sp.map σ) (e : g'.comp (ValSite.map f) = h.comp g) :
    (move p s n f).arrow.comp (vConst p s n v g').arrow =
      (vConst p s n u g).arrow.comp (TraySh.constMap h (cMap p s n σ)).arrow := by
  refine TraySh.Arrow.ext e (fun q => heq_of_eq ?_)
  have k : (smallConst u q).comp σ = smallConst v (ValSite.map f q) :=
    RingHom.ext fun b => (ValSite.natural_smallConst f u v σ w q b).symm
  change (Tray.Hom.id _).comp ((vConst p s n v g').app (ValSite.map f q)) = _
  rw [Tray.Hom.id_comp, vConst_app]
  exact ((mapConst_comp_cMap (Q := (input X).stalk q) p s n σ (smallConst u q)).trans
    (congrArg (mapConst p s n (Q := (input X).stalk q)) k)).symm

end

variable {S T : Sites J}

/-- The constant map, across diagrams of sites. -/
def constMap (u : ValBase G R) (g : (valSites.pre G).Map S) :
    TrayCoeffs.Map g (.const S (cTray p s n R)) (vCoeffs p s n G) where
  app i := vConst p s n (u.π i) (g.app i)
  naturality {i j} f := by
    have := vConst_natural p s n (u.π i) (g.app i) (G.map f) (u.π j) (g.app j)
      (.id R) (S.map f) (by simp [u.comm]) (g.naturality f).symm
    rw [cMap_id] at this
    exact this

variable (u : ValBase G R) (g : (valSites.pre G).Map S)

lemma constMap_app (i) : (constMap p s n u g).app i = vConst p s n (u.π i) (g.app i) := rfl

lemma constMap_natural (η : G ⟶ H) (v : ValBase H A) (g' : (valSites.pre H).Map T)
    (σ : A →+* R) (h : S.Map T)
    (w : v.pull η = u.pre σ) (e : g'.comp (valSites.preMap η) = h.comp g) :
    (pull p s n η).arrow.comp (constMap p s n v g').arrow =
      (constMap p s n u g).arrow.comp (TrayCoeffs.constMap h (cMap p s n σ)).arrow :=
  TrayCoeffs.Arrow.ext (funext fun i =>
    vConst_natural p s n (u.π i) (g.app i) (η.app i) (v.π i) (g'.app i) σ (h.app i)
      (congrArg (·.app i) w) (congrArg (·.app i) e))

lemma constMap_comp (h : S.Map T) :
    constMap p s n u (h.comp g) =
      (constMap p s n u g).comp (TrayCoeffs.constMap h (.id _)) :=
  TrayCoeffs.Map.ext (funext fun i => TraySh.Map.ext fun q =>
    (Tray.Hom.comp_id (((constMap p s n u g).app i).app q)).symm)

lemma reindex_constMap (F : I ⥤ J) :
    (constMap p s n u g).reindex F =
      constMap p s n (u.reindex F) (g.pre F) := rfl

variable {s n} in
lemma lower_constMap {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (constMap p s n u g).post (lowerMap p G k h) =
      (constMap p t m u g).pre (TrayCoeffs.constMap (.id S) (cLower p R k h)) :=
  TrayCoeffs.Map.ext (funext fun i => TraySh.Map.ext fun q =>
    lower_map (P := trivialInput R) (Q := (input (G.obj i)).stalk q) p k h
      ((trivialMap (u.π i) (g.app i)).stalk q))

lemma φ_constMap :
    (constMap p .coarse n u g).post (φMap p n G) =
      (constMap p .coarse n u g).pre (TrayCoeffs.constMap (.id S) (cφ p n R)) :=
  TrayCoeffs.Map.ext (funext fun i => TraySh.Map.ext fun q =>
    φ_natural (P := trivialInput R) (Q := (input (G.obj i)).stalk q)
      (n := n) (m := n) p (((constMap p .coarse n u g).app i).app q))

lemma constMap_pre (σ : A →+* R) :
    constMap p s n (u.pre σ) g =
      (constMap p s n u g).pre (TrayCoeffs.constMap (.id S) (cMap p s n σ)) := by
  apply TrayCoeffs.Map.arrow_injective
  have := constMap_natural p s n u g (𝟙 G) (u.pre σ) g σ (.id S)
    (by simp) (by simp)
  rwa [pull_id, TrayCoeffs.Arrow.id_comp, ← TrayCoeffs.Map.pre_arrow] at this

end Maps

/-! ## Formulas on rings -/

variable [ValOK p X]
variable {I J : Type*} [Category* I] [Category* J]
variable {G : J ⥤ PairScheme} [Admissible p G]
variable {R A : Type} [CommRing R] [CommRing A] [FontaineBase p R] [FontaineBase p A]
variable (u : ValBase G R) {S : Sites J} (g : (valSites.pre G).Map S)

attribute [local implicit_reducible] Sites.Map.id Geom.id

lemma vTray_cdga : (vTray p s n X).cdga = .only (PDSh p (input X) s n) := rfl

lemma cTray_cdga : (cTray p s n R).toCDGA = .only (PD p R s.len n) := rfl

lemma constMap_f (i q) :
    (((constMap p s n u g).app i).app q).f =
      PD.map p s.len n (show R →+* _ from ValSite.smallConst (u.π i) q) := rfl

lemma cMap_f (f : A →+* R) : (cMap p s n f).f = PD.map p s.len n f := rfl

variable {s n} in
lemma cLower_f {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (cLower p R k h).f = PD.lower (Cut.len_mono k) (by exact_mod_cast h) := rfl

lemma cφ_f : (cφ p n R).f = PD.φ := rfl

variable {s n} in
lemma lowerMap_f {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) (i q) :
    (((lowerMap p G k h).app i).app q).f =
      PD.lower (Cut.len_mono k) (by exact_mod_cast h) := rfl

lemma φMap_f (i q) : (((φMap p n G).app i).app q).f = PD.φ := rfl

end OAI.NumberTheory.Transcendence.Deep.PM
