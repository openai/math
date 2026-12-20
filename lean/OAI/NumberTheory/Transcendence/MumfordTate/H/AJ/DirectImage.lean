module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Galois
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Towers
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-!
# Direct image over a field

Fix a finite-type scheme X over k, coefficient M on Spec k. Take
direct image of the pullback; also evaluate at the geometric
point. We give the functorialities in X and M. Given a trivialization
over Ω, we map to geometric cochains via base change. We verify
naturality and equivariance of this model at the level of complexes.
The quasi-iso property is deferred (to avoid imposing dependencies
on the statement files).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.Model

open CategoryTheory AlgebraicGeometry Function

attribute [local irreducible] CxSh.Arrow.rg Geom.toStalk

variable {k : Type} [Field k] (X : SchFT k) (M : AbSh.{1,0} (site k))

abbrev pi : Geom (EtSite X.X) (site k) := EtSite.map X.π

abbrev coeff := (pi X).pullCx (M.single 0)

lemma coeff_ge : (coeff X M).IsGE 0 :=
  fun p => (AbSh.single.isGE M 0) ((pi X) p)

abbrev pull := (pi X).pullCxArrow (M.single 0)
lemma isPull : (pull X M).IsPull := Geom.isPull_pullCxArrow _ _

/-- Arithmetic cochains. -/
abbrev A := (coeff X M).Rsections

/-- On Spec k. -/
abbrev D := (pi X).Rpush (coeff X M)

/-- Identification with global sections (in particular Galois invariants). -/
def ι : A X M ⟶ₖ (D X M).globalCx := (pi X).globalToPush _

lemma bijective_ι (i) : Bijective ((ι X M).f i) :=
  bijective_iff_has_inverse.mpr ⟨_, fun x => Cx.Hom.congr_f (Geom.pushGlobal_toPush ..) x,
    fun x => Cx.Hom.congr_f (Geom.globalToPush_push ..) x⟩

variable {X M} {Y Z : SchFT k} {N L : AbSh.{1,0} (site k)}
    (f : Y ⟶ X) (u : M.Hom N) (g : Z ⟶ Y) (v : N.Hom L)

lemma square :
    (Geom.id _).comp (pi Y) = (pi X).comp (EtSite.map f.hom) := by
  rw [Geom.id_comp, pi, pi, ← EtSite.map_comp, f.over]

@[implicit_reducible]
def arrow : (coeff X M).Arrow (coeff Y N) :=
  (isPull X M).factor ((pull Y N).comp (u.single 0).arrow) _ (square f)

lemma arrow_base : (arrow f u).base = EtSite.map f.hom := rfl

lemma arrow_fac :
    (arrow f u).comp (pull X M) = (pull Y N).comp (u.single 0).arrow :=
  CxSh.Arrow.IsPull.factor_comp ..

lemma arrow_id : arrow (𝟙 X) (.id M) = .id _ := by
  refine (isPull X M).cancel EtSite.map_id ?_
  rw [arrow_fac, AbSh.Hom.single_id]
  exact (CxSh.Arrow.comp_id _).trans (CxSh.Arrow.id_comp _).symm

lemma arrow_comp :
    arrow (g ≫ f) (v.comp u) = (arrow g v).comp (arrow f u) := by
  refine (isPull X M).cancel (EtSite.map_comp ..) ?_
  rw [CxSh.Arrow.comp_assoc, arrow_fac, arrow_fac, ← CxSh.Arrow.comp_assoc, arrow_fac,
    CxSh.Arrow.comp_assoc, AbSh.Hom.single_comp, CxSh.Hom.comp_arrow]

def mapA : A X M ⟶ₖ A Y N := (arrow f u).rg

lemma mapA_id : mapA (𝟙 X) (.id M) = .id _ := by
  rw [mapA, arrow_id, CxSh.Arrow.rg_id]

lemma mapA_comp : mapA (g ≫ f) (v.comp u) = (mapA g v).comp (mapA f u) := by
  rw [mapA, arrow_comp, CxSh.Arrow.rg_comp]; rfl

lemma push_square :
    (Geom.id _).comp (pi Y) = (pi X).comp (arrow f u).base :=
  square f

def mapD : (D X M).Hom (D Y N) :=
  ((arrow f u).Rpush _ _ _ (push_square f u)).vertical rfl

lemma mapD_arrow :
    (mapD f u).arrow = (arrow f u).Rpush _ _ _ (push_square f u) := rfl

lemma mapD_id : mapD (𝟙 X) (.id M) = .id _ := by
  apply CxSh.Hom.arrow_injective
  rw [mapD_arrow]
  exact (CxSh.Arrow.Rpush_congr arrow_id rfl _
    ((Geom.id_comp _).trans (Geom.comp_id _).symm)).trans (CxSh.Arrow.Rpush_id _)

lemma mapD_comp : mapD (g ≫ f) (v.comp u) = (mapD g v).comp (mapD f u) := by
  apply CxSh.Hom.arrow_injective
  rw [CxSh.Hom.comp_arrow, mapD_arrow, mapD_arrow, mapD_arrow, CxSh.Arrow.Rpush_comp]
  exact CxSh.Arrow.Rpush_congr (arrow_comp ..) (Geom.id_comp _).symm _ _

lemma mapD_global :
    (mapD f u).arrow.global.comp (ι X M) = (ι Y N).comp (mapA f u) := by
  rw [mapA, CxSh.Arrow.rg]
  exact (arrow f u).god.globalToPush (push_square f u)

section
variable (X M) (x : (site k).pt)

/-- Stalk model. -/
abbrev B := (D X M).stalk x

def r : A X M ⟶ₖ B X M x := (pi X).toStalk _ x

lemma r_def : r X M x = ((D X M).globalEval x).comp (ι X M) := by
  rw [r, Geom.toStalk]; rfl

variable {x} {y z : (site k).pt}

def act (s : (site k).Gen x y) : B X M x ⟶ₖ B X M y := s.actCx _

lemma act_id : act X M (.id x) = .id _ := Site.Gen.id_actCx ..

lemma act_comp (t : (site k).Gen y z) (s : (site k).Gen x y) :
    act X M (t.comp s) = (act X M t).comp (act X M s) :=
  t.comp_actCx s _

lemma act_r (s : (site k).Gen x y) :
    (act X M s).comp (r X M x) = r X M y := by
  rw [r_def, r_def, ← Cx.Hom.comp_assoc]
  exact congrArg (fun u => Cx.Hom.comp u (ι X M)) (s.actCx_global (D X M))

variable {X M}

abbrev mapB (w : (site k).pt) : B X M w ⟶ₖ B Y N w := (mapD f u).app w

lemma act_mapB (s : (site k).Gen x y) :
    (act Y N s).comp (mapB f u x) = (mapB f u y).comp (act X M s) :=
  s.actCx_nat _

variable (x)

lemma mapB_id : mapB (𝟙 X) (.id M) x = .id _ := by
  rw [mapB, mapD_id]; rfl

lemma mapB_comp : mapB (g ≫ f) (v.comp u) x = (mapB g v x).comp (mapB f u x) := by
  rw [mapB, mapD_comp]; rfl

lemma mapB_r :
    (mapB f u x).comp (r X M x) = (r Y N x).comp (mapA f u) :=
  (arrow f u).toStalk (push_square f u) _

end

lemma changeA :
    (mapA (𝟙 Y) u).comp (mapA f (.id M)) = (mapA f (.id N)).comp (mapA (𝟙 X) u) := by
  rw [← mapA_comp, ← mapA_comp, Category.id_comp, Category.comp_id]
  rfl

lemma changeD :
    (mapD (𝟙 Y) u).comp (mapD f (.id M)) = (mapD f (.id N)).comp (mapD (𝟙 X) u) := by
  rw [← mapD_comp, ← mapD_comp, Category.id_comp, Category.comp_id]
  rfl

/-! ## Trivialization -/

variable (X) {Ω : Type} [Field Ω] (t : k →+* Ω)

abbrev geo : SchFT Ω := X.baseChange (Sp.map t)

abbrev proj : (geo X t).X ⟶ X.X := (X.cart (Sp.map t)).hom

variable {X} in
abbrev geoMap : geo Y t ⟶ geo X t := f.baseChange (Sp.map t)

abbrev bc := EtSite.map (Sp.map t)

lemma geo_square :
    (bc t).comp (pi (geo X t)) = (pi X).comp (EtSite.map (proj X t)) := by
  unfold bc pi proj
  rw [← EtSite.map_comp, ← EtSite.map_comp, SFT.Cart.over]

variable (P : Type) [AddCommGroup P]

abbrev D' : CxSh (site Ω) := (pi (geo X t)).Rpush (Et.coeff P _)

abbrev E := Et.cochain P (geo X t).X

abbrev into (x : (site Ω).pt) : E X t P ⟶ₖ (D' X t P).stalk x := (pi (geo X t)).toStalk _ x

lemma into_gen {x y : (site Ω).pt} (s : (site Ω).Gen x y) :
    (s.actCx _).comp (into X t P x) = into X t P y := by
  unfold into
  rw [Geom.toStalk, Geom.toStalk, Geom.pushToStalk, Geom.pushToStalk,
    ← Cx.Hom.comp_assoc]
  exact congrArg (fun u => Cx.Hom.comp u _) (s.actCx_global (D' X t P))

variable [IsAlgClosed Ω]

lemma center (x : (site Ω).pt) : (site Ω).IsCenter x :=
  fun _ => (EtSite.eval_bijective_of_strict _ (isStrictCenter_field _)).surjective

lemma bijective_into (x i) : Bijective ((into X t P x).f i) :=
  Geom.toStalk_bijective _ _ (center x) i

lemma cancel_into {C : Cx} {a b : C ⟶ₖ E X t P} {x}
    (h : (into X t P x).comp a = (into X t P x).comp b) : a = b :=
  Cx.Hom.ext fun i y => (bijective_into X t P x i).injective (Cx.Hom.congr_f h y)

abbrev point : (site k).pt := bc t (closedPt Ω)

variable {P} (e : M.stalk (point t) ≃+ P)

@[implicit_reducible]
def baseArrow : (M.single 0).Arrow (Et.coeff P (Sp Ω)) :=
  .ofHom (bc t) (toConst (M := (bc t).pullCx (M.single 0)) (closedPt Ω)
    (Cx.single.map 0 e.toAddMonoidHom))

lemma baseArrow_app :
    (baseArrow t e).app (closedPt Ω) = Cx.single.map 0 e.toAddMonoidHom :=
  toConst_self ..

lemma baseArrow_pull : (baseArrow t e).IsPull :=
  fun q i => toConst_bijective _ _ q i
    ⟨Cx.single.map_f_injective _ _ _ e.injective, Cx.single.map_f_surjective _ _ _ e.surjective⟩

@[implicit_reducible]
def trivialize : (coeff X M).Arrow (Et.coeff P (geo X t).X) :=
  (isPull X M).factor ((CxSh.Arrow.const (pi (geo X t)) (.id _)).comp (baseArrow t e)) _
    (geo_square X t)

lemma trivialize_base : (trivialize X t e).base = EtSite.map (proj X t) := rfl

lemma trivialize_fac :
    (trivialize X t e).comp (pull X M) =
      (CxSh.Arrow.const (pi (geo X t)) (.id _)).comp (baseArrow t e) :=
  CxSh.Arrow.IsPull.factor_comp ..

lemma trivialize_pull : (trivialize X t e).IsPull := by
  apply (isPull X M).of_comp
  rw [trivialize_fac]
  exact (CxSh.Arrow.isPull_const_id _ _).comp (baseArrow_pull t e)

lemma trivialize_square :
    (bc t).comp (pi (geo X t)) = (pi X).comp (trivialize X t e).base :=
  geo_square X t

@[implicit_reducible]
def alpha : (D X M).Arrow (D' X t P) :=
  (trivialize X t e).Rpush _ _ _ (trivialize_square X t e)

/-- The base-change map. -/
def j : B X M (point t) ⟶ₖ E X t P :=
  ((into X t P _).binv (bijective_into X t P _)).comp
    ((alpha X t e).app (closedPt Ω))

lemma into_j :
    (into X t P (closedPt Ω)).comp (j X t e) =
      (alpha X t e).app (closedPt Ω) := by
  rw [j, ← Cx.Hom.comp_assoc, Cx.Hom.comp_binv, Cx.Hom.id_comp]

/-- After evaluation at the stalk, this gives precisely the pullback
on absolute cochains. -/
lemma j_r :
    (j X t e).comp (r X M (point t)) = (trivialize X t e).rg := by
  apply cancel_into X t P (x := closedPt Ω)
  rw [← Cx.Hom.comp_assoc, into_j]
  exact (trivialize X t e).toStalk (trivialize_square X t e) _

lemma qiso_j (h : ((alpha X t e).app (closedPt Ω)).Qiso) : (j X t e).Qiso :=
  (Cx.Hom.qiso_of_bijective _ (bijective_into X t P (closedPt Ω))).cancel_left
    (by rw [into_j]; exact h)

/-! ### Geometric side with constants -/

-- We compare constants both vertically (naturality)
-- and over σ (equivariance).
section

omit [IsAlgClosed Ω]

variable {X} {Q : Type} [AddCommGroup Q]
    (w : (geo Y t).X ⟶ (geo X t).X) (b : P →+ Q)
    {i : Geom (site Ω) (site Ω)}

abbrev geoArrow := CxSh.Arrow.const (EtSite.map w) (Cx.single.map 0 b)

lemma geoArrow_fac
    (h : i.comp (pi (geo Y t)) = (pi (geo X t)).comp (EtSite.map w)) :
    (geoArrow t w b).comp (.const (pi (geo X t)) (.id _)) =
      (CxSh.Arrow.const (pi (geo Y t)) (.id _)).comp (.const i (Cx.single.map 0 b)) := by
  unfold geoArrow
  rw [← CxSh.Arrow.const_comp, ← CxSh.Arrow.const_comp, h]
  rfl

variable (h : i.comp (pi (geo Y t)) = (pi (geo X t)).comp (EtSite.map w))

abbrev beta : (D' X t P).Arrow (D' Y t Q) :=
  (geoArrow t w b).Rpush _ _ _ h

lemma beta_into (x : (site Ω).pt) :
    ((beta t w b h).app x).comp (into X t P (i x)) =
      (into Y t Q x).comp ((Et.post _ b).comp (Et.pull P w)) := by
  rw [Et.rg_post_pull]
  exact (geoArrow t w b).toStalk h x

end

/-! ### Naturality -/

section
variable {X} {Q : Type} [AddCommGroup Q] (e' : N.stalk (point t) ≃+ Q)
    (b : P →+ Q)
    (h : ∀ x, b (e x) = e' (u.app _ x))

include h

lemma base_natural :
    (CxSh.Arrow.const (.id _) (Cx.single.map 0 b)).comp (baseArrow t e) =
      (baseArrow t e').comp (u.single 0).arrow := by
  rw [eq_arrow_iff _ _ ((Geom.comp_id _).trans (Geom.id_comp _).symm)
    (closedPt Ω) (Site.Gen.id (point t)) (.id _) rfl]
  suffices hh : (Cx.single.map 0 b).comp ((baseArrow t e).app (closedPt Ω)) =
    ((baseArrow t e').app (closedPt Ω)).comp (Cx.single.map 0 (u.app (point t))) from
    congrArg (fun v => Cx.Hom.comp v ((Site.Gen.id (point t)).actCx (M.single 0))) hh
  rw [baseArrow_app, baseArrow_app, ← Cx.single.map_comp, ← Cx.single.map_comp]
  exact congrArg _ (AddMonoidHom.ext h)

lemma trivialize_natural :
    (geoArrow t (geoMap f t).hom b).comp (trivialize X t e) =
      (trivialize Y t e').comp (arrow f u) := by
  apply (isPull X M).cancel
  · change (EtSite.map (proj X t)).comp (EtSite.map (geoMap f t).hom) =
      (EtSite.map f.hom).comp (EtSite.map (proj Y t))
    rw [← EtSite.map_comp, ← EtSite.map_comp]
    exact congrArg _ (SFT.baseChange_cart f _)
  · rw [CxSh.Arrow.comp_assoc, trivialize_fac, CxSh.Arrow.comp_assoc, arrow_fac,
      ← CxSh.Arrow.comp_assoc, ← CxSh.Arrow.comp_assoc (trivialize Y t e'),
      trivialize_fac, geoArrow_fac _ _ _ (square (geoMap f t)),
      CxSh.Arrow.comp_assoc, base_natural u t e e' b h, CxSh.Arrow.comp_assoc]

lemma alpha_natural :
    (beta t (geoMap f t).hom b (square (geoMap f t))).comp (alpha X t e) =
      (alpha Y t e').comp (mapD f u).arrow := by
  rw [mapD_arrow]
  unfold beta alpha
  rw [CxSh.Arrow.Rpush_comp, CxSh.Arrow.Rpush_comp]
  exact CxSh.Arrow.Rpush_congr (trivialize_natural f u t e e' b h)
    ((Geom.comp_id _).trans (Geom.id_comp _).symm) _ _

lemma j_natural :
    ((Et.post _ b).comp (Et.pull P (geoMap f t).hom)).comp (j X t e) =
      (j Y t e').comp (mapB f u (point t)) := by
  apply cancel_into Y t Q (x := closedPt Ω)
  rw [← Cx.Hom.comp_assoc, ← Cx.Hom.comp_assoc (into Y t Q _) (j Y t e'), into_j,
    ← beta_into _ _ _ (square (geoMap f t)), Cx.Hom.comp_assoc]
  erw [into_j]
  exact eq_of_heq (CxSh.Arrow.app_heq_of_eq (alpha_natural f u t e e' b h) _)

lemma post_j :
    (Et.post _ b).comp (j X t e) = (j X t e').comp (mapB (𝟙 X) u (point t)) := by
  rw [← j_natural (𝟙 X) u t e e' b h, geoMap, SFT.baseChange_id]
  rw [SFT.id_hom, Et.pull_id, Cx.Hom.comp_id]

omit h in
lemma pull_j :
    (Et.pull P (geoMap f t).hom).comp (j X t e) =
      (j Y t e).comp (mapB f (.id M) (point t)) := by
  rw [← j_natural f (.id M) t e e (.id P) (fun _ => rfl), Et.post_id, Cx.Hom.id_comp]

end

/-! ### Equivariance -/

section

lemma act_single {S : Site} {x y : S.pt} (g : S.Gen x y) (F : AbSh S) :
    g.actCx (F.single 0) = Cx.single.map 0 (g.actAdd F.sheets) :=
  Cx.Hom.ext fun i z => Cx.single.ext
    (g.act_map (AbSh.single.val 0 F i).map z).symm

variable [Algebra k Ω]
    (d : M.stalk (pt k Ω) ≃+ P)
    (σ : Gal(Ω/k)) (b : P →+ P)
    (eq : ∀ x, b (d x) = d ((gen σ).act M.sheets x))

include eq in
lemma base_σ :
    (CxSh.Arrow.const (shift σ) (Cx.single.map 0 b)).comp (baseArrow (algebraMap k Ω) d) =
      baseArrow (algebraMap k Ω) d := by
  apply (compat_iff σ (baseArrow (algebraMap k Ω) d).hom
    (CxSh.Arrow.const (shift σ) (Cx.single.map 0 b)).hom).mpr
  change (Cx.single.map 0 b).comp (((move σ).actCx (.const _ (Cx.single 0 P))).comp
      ((baseArrow (algebraMap k Ω) d).app (closedPt Ω))) =
    ((baseArrow (algebraMap k Ω) d).app (closedPt Ω)).comp ((gen σ).actCx _)
  rw [Site.Gen.actCx_const, baseArrow_app, act_single]
  erw [Cx.Hom.id_comp, ← Cx.single.map_comp, ← Cx.single.map_comp]
  exact congrArg _ (AddMonoidHom.ext eq)

variable
    (w : SFT.Cart (sp σ) (geo X (algebraMap k Ω)) (geo X (algebraMap k Ω)))
    (hw : w.hom ≫ proj X (algebraMap k Ω) = proj X (algebraMap k Ω))

omit [IsAlgClosed Ω] in
lemma square_σ :
    (shift σ).comp (pi (geo X (algebraMap k Ω))) =
      (pi (geo X (algebraMap k Ω))).comp (EtSite.map w.hom) := by
  unfold shift pi
  rw [← EtSite.map_comp, ← EtSite.map_comp, SFT.Cart.over]

include eq hw

lemma trivialize_σ :
    (geoArrow (algebraMap k Ω) w.hom b).comp (trivialize X (algebraMap k Ω) d) =
      trivialize X (algebraMap k Ω) d := by
  apply (isPull X M).cancel
  · exact (EtSite.map_comp ..).symm.trans (congrArg _ hw)
  · rw [CxSh.Arrow.comp_assoc, trivialize_fac, ← CxSh.Arrow.comp_assoc,
      geoArrow_fac _ _ _ (square_σ X σ w), CxSh.Arrow.comp_assoc,
      base_σ d σ b eq]

lemma alpha_σ :
    (beta (algebraMap k Ω) w.hom b (square_σ X σ w)).comp (alpha X (algebraMap k Ω) d) =
      alpha X (algebraMap k Ω) d := by
  unfold beta alpha
  rw [CxSh.Arrow.Rpush_comp]
  exact CxSh.Arrow.Rpush_congr (trivialize_σ X d σ b eq w hw) (base_shift σ) _ _

/-- Equivariance of base change, with arbitrary twisted coefficients. -/
theorem equivariance :
    ((Et.post _ b).comp (Et.pull P w.hom)).comp (j X (algebraMap k Ω) d) =
      (j X (algebraMap k Ω) d).comp (act X M (gen σ)) := by
  apply cancel_into X (algebraMap k Ω) P (x := closedPt Ω)
  rw [← Cx.Hom.comp_assoc, ← Cx.Hom.comp_assoc (into ..) (j ..), into_j,
    ← beta_into _ _ _ (square_σ X σ w), Cx.Hom.comp_assoc,
    ← into_gen _ _ _ (move σ), Cx.Hom.comp_assoc, into_j]
  exact (compat_iff σ (alpha X (algebraMap k Ω) d).hom
    (beta (algebraMap k Ω) w.hom b (square_σ X σ w)).hom).mp
      (alpha_σ X d σ b eq w hw)

end

/-! ### Identifications -/

section
variable {X}

lemma arrow_unique (a : (coeff X M).Arrow (coeff Y N))
    (b : a.base = EtSite.map f.hom)
    (h : a.comp (pull X M) = (pull Y N).comp (u.single 0).arrow) :
    a = arrow f u :=
  (isPull X M).cancel b (h.trans (arrow_fac f u).symm)

variable (X)

lemma arrow_scheme_fac :
    (arrow f (.id M)).comp (pull X M) = pull Y M := by
  rw [arrow_fac, AbSh.Hom.single_id]
  exact CxSh.Arrow.comp_id _

lemma arrow_scheme_pull : (arrow f (.id M)).IsPull :=
  (isPull X M).of_comp (by rw [arrow_scheme_fac]; exact isPull Y M)

lemma arrow_coeff :
    arrow (𝟙 X) u = ((pi X).pullCxHom (u.single 0)).arrow :=
  (arrow_unique _ _ _ EtSite.map_id.symm ((pi X).pullCxArrow_square _)).symm

lemma mapA_coeff :
    mapA (𝟙 X) u = ((pi X).pullCxHom (u.single 0)).rg := by
  rw [mapA, arrow_coeff, CxSh.Hom.rg_arrow]

lemma mapD_coeff :
    mapD (𝟙 X) u = ((pi X).pullCxHom (u.single 0)).Rpush (pi X) := by
  apply CxSh.Hom.arrow_injective
  rw [mapD_arrow, CxSh.Hom.arrow_Rpush]
  exact CxSh.Arrow.Rpush_congr (arrow_coeff ..) rfl _ _

lemma baseArrow_base : (baseArrow t e).base = bc t := rfl

lemma baseArrow_unique
    (a : ((bc t).pullCx (M.single 0)).Hom (Et.coeff P (Sp Ω)))
    (h : a.app (closedPt Ω) = Cx.single.map 0 e.toAddMonoidHom) :
    CxSh.Arrow.ofHom _ a = baseArrow t e := by
  rw [eq_arrow_iff (.ofHom _ a) (baseArrow t e) rfl (closedPt Ω) (Site.Gen.id (point t)) (.id _) rfl]
  exact congrArg (fun m => Cx.Hom.comp m _) (h.trans (baseArrow_app t e).symm)

lemma trivialize_unique
    (c : (coeff X M).Arrow (Et.coeff P (geo X t).X))
    (b : c.base = EtSite.map (proj X t))
    (h : c.comp (pull X M) =
      (CxSh.Arrow.const (pi (geo X t)) (.id _)).comp (baseArrow t e)) :
    c = trivialize X t e :=
  (isPull X M).cancel b (h.trans (trivialize_fac X t e).symm)

end
end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge.Model

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge

open CategoryTheory AlgebraicGeometry Function

namespace Fixed

variable {G : Type*} {V : Type*} {W : Type*} [AddCommGroup V] [AddCommGroup W]
    {f : V →+ W} {ρ : G → W →+ W}
    (hf : Fixed f ρ)
include hf

/-- Transport fixedness along vertical isos pointing in. -/
lemma transport
    {V' : Type*} {W' : Type*} [AddCommGroup V'] [AddCommGroup W']
    {g : V' →+ W'} {σ : G → W' →+ W'}
    (a : V' →+ V) (b : W' →+ W) (ha : Bijective a) (hb : Injective b)
    (w : ∀ x, b (g x) = f (a x))
    (nat : ∀ s y, b (σ s y) = ρ s (b y)) :
    Fixed g σ where
  inj := fun _ _ e => ha.injective (hf.inj (by rw [← w, ← w, e]))
  invariant x s := hb (by rw [nat, w, hf.invariant])
  lift y hy := by
    obtain ⟨x,hx⟩ := hf.lift (b y) fun s => by rw [← nat, hy]
    obtain ⟨x,rfl⟩ := ha.surjective x
    exact ⟨x,hb ((w x).trans hx)⟩

lemma pre
    {V' : Type*} [AddCommGroup V']
    {g : V' →+ W}
    (a : V' →+ V) (ha : Bijective a) (w : g = f.comp a) :
    Fixed g ρ :=
  hf.transport a (.id _) ha injective_id (fun _ => by rw [w]; rfl) (fun _ _ => rfl)

lemma reparam {H : Type*} (s : H → G) (hs : Surjective s) :
    Fixed f (fun h => ρ (s h)) where
  inj := hf.inj
  invariant x _ := hf.invariant x _
  lift y hy := hf.lift y (hs.forall.mpr hy)

end Fixed

variable {k : Type} (Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [CharZero k] [Algebra.IsAlgebraic k Ω]

lemma fixed_global (F : CxSh (site k)) (i) :
    Fixed ((F.globalEval (pt k Ω)).f i) (fun σ => ((gen σ).actCx F).f i) := by
  have move (x : (F.sheets i).Sections) (σ) : ((gen σ).actCx F).f i (x (pt k Ω) ()) = x (pt k Ω) () :=
    (gen σ).act_global (show (F.sheets i).Sections from x).isGlobal
  exact {
    inj := fun x y e => ((sections _ _).mp (move x)).unique rfl e.symm
    invariant := move
    lift := fun y hy => ((sections _ _).mp hy).exists
  }

namespace Model

variable (X : SchFT k) (M : AbSh.{1,0} (site k)) (i : ℤ)

/-- Arithmetic cochains are the Galois invariants. -/
theorem fixed_r :
    Fixed ((r X M (pt k Ω)).f i) (fun σ => (act X M (gen σ)).f i) :=
  (fixed_global Ω (D X M) i).pre ((ι X M).f i) (bijective_ι X M i) (by rw [r_def]; rfl)

omit [Algebra.IsAlgebraic k Ω]

theorem lc_act (x : (B X M (pt k Ω)).E i) :
    IsLocallyConstant (fun σ => (act X M (gen σ)).f i x) :=
  lc ((D X M).sheets i) x

theorem lc_act_H (x : (B X M (pt k Ω)).H i) :
    IsLocallyConstant (fun σ => (act X M (gen σ)).H i x) := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj x
  simp_rw [Cx.Hom.H_cl _ hz]
  exact (lc_act Ω X M i z).comp _

end Model
end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge
