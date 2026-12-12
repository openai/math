module

public import OAI.NumberTheory.Transcendence.Deep.CDGASh.Hcell
public import OAI.NumberTheory.Transcendence.Deep.Et.Hcell
public import OAI.NumberTheory.Transcendence.Deep.Et.AdicOps

/-!
# Mapping from étale cohomology by a scalar map

Given a CDGA on a diagram of sites over étale sites, with scalar map
from R, map cell étale cohomology (constant coefficients R)
into cell cohomology with those CDGA coefficients.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-! ## Mapping from constant coefficients -/

variable {R R' : Type*} [CommRing R] [CommRing R']

namespace CDGASh.ConstMap

variable {S : Site} {T : Site} {A : CDGASh S} (c : A.ConstMap R)

/-- Arrow from constant coefficients over another site. -/
@[implicit_reducible]
def over (g : Geom S T) :
    (CxSh.const T (Cx.single 0 R)).Arrow A.cx where
  base := g
  app := c.single.app
  map i := by
    change (g.pullSheets (.const T _)).Map _ _
    rw [Geom.pull_const]
    exact c.single.map i

lemma over_comp (g : Geom S T) :
    c.over g = c.single.arrow.comp (.const g (.id _)) :=
  CxSh.Arrow.ext (Geom.comp_id _).symm (fun _ => .refl _)

end CDGASh.ConstMap

variable {I J : Type*} [Category* I] [Category* J]
variable {S : Sites J} {T : Sites J} {U : Sites J} {V : Sites J}

namespace CDGACoeffs.ConstMap

variable {A : CDGACoeffs S} {B : CDGACoeffs T} (c : A.ConstMap R)

@[implicit_reducible]
def over (g : S.Map U) : (U.constants R).Arrow A.cx where
  app i := (c.app i).over (g.app i)
  naturality f := by
    rw [CDGASh.ConstMap.over_comp, CDGASh.ConstMap.over_comp]
    exact (c.single.arrow.comp (.const g (.id _))).naturality f

lemma over_app (g : S.Map U) (i) : (c.over g).app i = (c.app i).over (g.app i) := rfl
lemma over_base (g : S.Map U) : (c.over g).base = g := rfl

lemma over_comp (g : S.Map U) :
    c.over g = c.single.arrow.comp (.const g (.id _)) :=
  Coeffs.Arrow.ext (funext fun i => (c.app i).over_comp _)

variable {c} in
lemma Maps.over {d : B.ConstMap R'} {u : A.Arrow B} {σ : R →+* R'}
    {g : S.Map U} {g' : T.Map V} {k : V.Map U}
    (h : c.Maps d σ u) (e : g.comp u.base = k.comp g') :
    u.cx.comp (c.over g) =
      (d.over g').comp (.const k (Cx.single.map 0 σ.toAddMonoidHom)) := by
  rw [over_comp, ← Coeffs.Arrow.comp_assoc, h.single, Coeffs.Arrow.comp_assoc,
    ← Coeffs.Arrow.const_comp, e, over_comp, Coeffs.Arrow.comp_assoc,
    ← Coeffs.Arrow.const_comp]; simp

end CDGACoeffs.ConstMap

variable {F G : J ⥤ Scheme.{0}}

lemma Et.viaPost_viaPull_rg {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : G ⟶ F) (a : M →+ N) :
    (viaPost G a).comp (viaPull M f) =
      (Coeffs.Arrow.const (etSites.preMap f) (Cx.single.map 0 a)).rg :=
  Cx.NatX.ext fun j => rg_post_pull a (f.app j.unop)

/-! ## Over étale sites -/

namespace CDGACoeffs.ConstMap

attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

variable {A : CDGACoeffs S} {B : CDGACoeffs T} (c : A.ConstMap R)
variable (g : S.Map (etSites.pre F))

def fromEtCx : Cx.NatX (Et.via F R) A.cx.Rsections :=
  (c.over g).rg

lemma fromEtCx_app (j : Jᵒᵖ) :
    (c.fromEtCx g).app j = ((c.app j.unop).over (g.app j.unop)).rg := rfl

lemma reindex_fromEtCx (K : I ⥤ J) :
    (c.fromEtCx g).whisker K.op =
      (c.reindex K).fromEtCx (F := K ⋙ F) (g.pre K) := rfl

variable {c g} in
lemma Maps.fromEtCx {d : B.ConstMap R'} {u : A.Arrow B} {σ : R →+* R'}
    {g' : T.Map (etSites.pre G)} {f : G ⟶ F}
    (h : c.Maps d σ u)
    (e : g.comp u.base = (etSites.preMap f).comp g') :
    u.cx.rg.comp (c.fromEtCx g) =
      (d.fromEtCx g').comp ((Et.viaPost G σ.toAddMonoidHom).comp (Et.viaPull R f)) := by
  rw [Et.viaPost_viaPull_rg]
  exact (Coeffs.Arrow.rg_comp u.cx (c.over g)).symm.trans
    ((congrArg Coeffs.Arrow.rg (h.over e)).trans (Coeffs.Arrow.rg_comp ..))

variable (W : Cell J) (i : ℤ)

/-- Map from étale cell cohomology with constant coefficients. -/
def fromEt : W.HEX F R i →+ A.hcell W i :=
  (W.cohNat (c.fromEtCx g)).H i

lemma fromEt_cx : c.fromEt g W i = (W.cohNat (c.fromEtCx g)).H i := rfl

lemma fromEt_over (x : W.HEX F R i) :
    c.fromEt g W i x = (c.over g).hcell W i (W.hcellEX F R i x) := rfl

lemma fromEt_hcell (x : W.HEX F R i) :
    c.fromEt g W i x = c.hcell W i (g.restrict W R i (W.hcellEX F R i x)) := by
  rw [fromEt_over, over_comp, Coeffs.Arrow.hcell_comp, Coeffs.Hom.hcell_arrow]; rfl

lemma fromEt_smul (r : R) (x : W.HEX F R i) :
    c.fromEt g W i (r • x) = c.act r (c.fromEt g W i x) := by
  rw [fromEt_hcell, map_smul, Sites.Map.restrict_smul, hcell_smul, fromEt_hcell]

variable {W} in
lemma hpull_fromEt {W' : Cell J} (f : W' ⟶ W) (x : W.HEX F R i) :
    A.cx.hpull f i (c.fromEt g W i x) =
      c.fromEt g W' i (Cell.pullEX F R i f x) := by
  rw [fromEt_hcell, hpull_hcell, Sites.Map.hpull_restrict,
    fromEt_hcell, Cell.hcellEX_pullEX]

lemma hpre_fromEt (K : I ⥤ J) (X : Cell I) (x : (X.map K).HEX F R i) :
    A.cx.hpre K X i (c.fromEt g _ i x) =
      (c.reindex K).fromEt (F := K ⋙ F) (g.pre K) X i (X.mapEX K F R i x) := by
  rw [fromEt_hcell, hpre_hcell, Sites.Map.hpre_restrict,
    fromEt_hcell, Cell.hcellEX_mapEX]

variable {W i}

variable {c g} in
lemma Maps.fromEt {d : B.ConstMap R'} {u : A.Arrow B} {σ : R →+* R'}
    {g' : T.Map (etSites.pre G)} (f : G ⟶ F)
    (h : c.Maps d σ u)
    (e : g.comp u.base = (etSites.preMap f).comp g') (x : W.HEX F R i) :
    u.hcell W i (c.fromEt g W i x) =
      d.fromEt g' W i (W.postEX G i σ.toAddMonoidHom (W.natEX R i f x)) := by
  rw [fromEt_hcell, h.hcell, Sites.Map.contra_restrict, e,
    fromEt_hcell, Cell.hcellEX_postEX, Cell.hcellEX_natEX,
    Sites.Map.contra_restrict, Sites.Map.comp_id, Sites.Map.restrict_contra]

variable {c} in
lemma Maps.fromEt_hom {B : CDGACoeffs S} {d : B.ConstMap R'} {u : A.Hom B}
    {σ : R →+* R'} (h : c.Maps d σ u.arrow) (x : W.HEX F R i) :
    u.hcell W i (c.fromEt g W i x) = d.fromEt g W i (W.postEX F i σ.toAddMonoidHom x) := by
  rw [← Map.arrow_hcell, h.fromEt (g' := g) (𝟙 F) (by simp [Map.arrow_base]),
    Cell.natEX_id, LinearMap.id_apply]

lemma fromEt_pre (σ : R' →+* R) (x : W.HEX F R' i) :
    (c.pre σ).fromEt g W i x = c.fromEt g W i (W.postEX F i σ.toAddMonoidHom x) := by
  rw [← Maps.fromEt_hom (u := .id A) g (c.maps_pre σ), Map.hcell_id]; rfl

lemma fromEt_post {B : CDGACoeffs S} (u : A.Hom B) (x : W.HEX F R i) :
    u.hcell W i (c.fromEt g W i x) = (c.post u.arrow).fromEt g W i x := by
  rw [(c.maps_post u.arrow).fromEt_hom, show (RingHom.id R).toAddMonoidHom =
    AddMonoidHom.id _ from rfl, Cell.postEX_id]
  rfl

lemma shift_fromEt {s j : ℤ} (h : s + j = i) (x : (W.shift s).HEX F R i) :
    W.HShift A.cx.Rsections h (c.fromEt g _ i x) =
      c.fromEt g W j (W.shiftEX F R h x) :=
  Cell.HShift_nat (Et.via F R) h (c.fromEtCx g) x

lemma single_fromEt {j : J} (x : (Cell.single j).HEX F R i) :
    (Cell.cohSingleIso A.cx.Rsections j).hom.H i (c.fromEt g _ i x) =
      ((c.app j).over (g.app j)).rg.H i (Cell.singleEX F R i j x) :=
  Cx.Hom.H_square (Cell.cohSingleIso_nat _ (c.fromEtCx g) j) i x

end CDGACoeffs.ConstMap
end OAI.NumberTheory.Transcendence
