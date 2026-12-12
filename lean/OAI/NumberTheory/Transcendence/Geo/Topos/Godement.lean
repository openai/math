module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Semi
public import OAI.NumberTheory.Transcendence.Geo.Topos.Step

/-!
# Godement hypercohomology

* `A.cosimp`: Godement semicosimplicial resolution.
* `A.god`: product total as sheaf.
* `A.cochains U`: sections over an object U; `A.Rsections`: global.
* `A.cochainUnpack U`: identifies with total of sections;
  differential alternating sum of cofaces plus sign times vertical differential
  (i.e. horizontal-first totalization).
* `A.augment`: augmentation from A.

No boundedness convention on the input. For comparison to derived
sections see separate files (usually bounded below).

Maps:
* `u.god` for arrows (coefficients + geometry) or ordinary chain maps.
* `u.onCochains k` for arrow with map of domains `k : Sh.Piece u.base U V`;
  `u.onCochains U` for chain map.
* `u.rg` global.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L]
variable (A : CxSh S)

@[implicit_reducible]
def cosimp : Semi A.step where
  face := A.coface
  face_face := @coface_coface S A

instance [A.Scalar K] : A.cosimp.IsLinear K where
  linear i := A.coface_linear i

@[implicit_reducible]
def god : CxSh S := A.cosimp.tot

instance scalarGod [A.Scalar K] : A.god.Scalar K :=
  (inferInstance : A.cosimp.tot.Scalar K)

lemma isAug_coact : A.cosimp.IsAug A.coact := A.coface_coact

def augment : A.Hom A.god := A.cosimp.aug A.coact A.isAug_coact

lemma augment_linear [A.Scalar K] : A.augment.Linear K :=
  Semi.linear_aug A.isAug_coact A.coact_linear

abbrev cochains (U : Sh S) : Cx := A.god.sectionCx U

abbrev Rsections : Cx := A.cochains (Sh.const S Unit)

def cochainUnpack (U : Sh S) : A.cochains U ⟶ₖ (A.cosimp.sec U).tot :=
  A.cosimp.unpack U

def cochainPack (U : Sh S) : (A.cosimp.sec U).tot ⟶ₖ A.cochains U :=
  A.cosimp.pack U

lemma cochainUnpack_bijective (U : Sh S) (i : ℤ) :
    Function.Bijective ((A.cochainUnpack U).f i) :=
  A.cosimp.unpack_bijective U i

@[simp] lemma cochainUnpack_pack {U : Sh S} (i x) :
    (A.cochainUnpack U).f i ((A.cochainPack U).f i x) = x :=
  A.cosimp.unpack_pack x

@[simp] lemma cochainPack_unpack {U : Sh S} (i x) :
    (A.cochainPack U).f i ((A.cochainUnpack U).f i x) = x :=
  A.cosimp.pack_unpack x

lemma cochainUnpack_linear [A.Scalar K] (U : Sh S) :
    (A.cochainUnpack U).Linear K :=
  A.cosimp.linear_unpack U

lemma cochainPack_linear [A.Scalar K] (U : Sh S) :
    (A.cochainPack U).Linear K :=
  A.cosimp.linear_pack U

lemma cochainUnpack_res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (A.cochainUnpack V).comp (A.god.res k) =
      (A.cosimp.res k).tot.comp (A.cochainUnpack U) :=
  A.cosimp.unpack_res k

/-- From sections into cochains. -/
def intoCochains (U : Sh S) : A.sectionCx U ⟶ₖ A.cochains U :=
  A.augment.onSection U

def intoRsections : A.globalCx ⟶ₖ A.Rsections :=
  A.intoCochains (Sh.const S Unit)

lemma cochainUnpack_into (U : Sh S) :
    (A.cochainUnpack U).comp (A.intoCochains U) =
      (A.cosimp.sec U).aug (A.coact.onSection U) (A.isAug_coact.sec U) :=
  Semi.unpack_aug A.isAug_coact _

lemma intoCochains_linear [A.Scalar K] (U : Sh S) :
    (A.intoCochains U).Linear K :=
  A.augment_linear.onSection U

lemma intoRsections_linear [A.Scalar K] :
    A.intoRsections.Linear K :=
  A.intoCochains_linear _

lemma intoCochains_res {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (A.god.res k).comp (A.intoCochains U) =
      (A.intoCochains V).comp (A.res k) := rfl

def godProj (p : S.pt) : A.god.stalk p ⟶ₖ (A.cosimp.stalk p).tot :=
  A.cosimp.proj p

lemma godProj_linear [A.Scalar K] (p : S.pt) : (A.godProj p).Linear K :=
  A.cosimp.tower.linear_proj p

lemma eval_cochainUnpack (U : Sh S) (p : S.pt) (x : U p) :
    (A.cosimp.eval U p x).tot.comp (A.cochainUnpack U) =
      (A.godProj p).comp (A.god.sectionEval U p x) :=
  A.cosimp.eval_unpack U p x

lemma godProj_augment (p : S.pt) :
    (A.godProj p).comp (A.augment.app p) =
      (A.cosimp.stalk p).aug (A.coact.app p) (A.isAug_coact.stalk p) :=
  Semi.proj_aug A.isAug_coact p

variable {A}

namespace Arrow
variable {B : CxSh T} {C : CxSh R}
variable {U : Sh S} {V : Sh T} {W : Sh R}

@[implicit_reducible]
def cosimp (u : A.Arrow B) : A.cosimp.Arrow B.cosimp where
  base := u.base
  stalk p := {
    app n := (u.step n).app p
    comm i := eq_of_heq (congr_heq_app (u.coface i) p) }
  map n := (u.step n).map

lemma cosimp_app (u : A.Arrow B) (n : ℕ) :
    u.cosimp.app n = u.step n := rfl

lemma cosimp_id : (id A).cosimp = .id _ :=
  Semi.Arrow.ext step_id

lemma cosimp_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).cosimp = v.cosimp.comp u.cosimp :=
  Semi.Arrow.ext (step_comp v u)

@[implicit_reducible]
def god (u : A.Arrow B) : A.god.Arrow B.god := u.cosimp.tot

lemma god_base (u : A.Arrow B) : u.god.base = u.base := rfl

@[simp] lemma god_id : (id A).god = .id _ :=
  (congrArg Semi.Arrow.tot cosimp_id).trans Semi.Arrow.tot_id

lemma god_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).god = v.god.comp u.god :=
  (congrArg Semi.Arrow.tot (cosimp_comp v u)).trans (Semi.Arrow.tot_comp _ _)

lemma godProj_god (u : A.Arrow B) (p : T.pt) :
    (B.godProj p).comp (u.god.app p) =
      (u.cosimp.stalk p).tot.comp (A.godProj (u.base p)) :=
  u.cosimp.proj_tot p

lemma augment (u : A.Arrow B) :
    B.augment.arrow.comp u = u.god.comp A.augment.arrow :=
  u.cosimp.map_aug A.isAug_coact B.isAug_coact u (coact_naturalityArrow u)

def onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    A.cochains U ⟶ₖ B.cochains V :=
  u.god.onSection k

def rg (u : A.Arrow B) : A.Rsections ⟶ₖ B.Rsections :=
  u.god.global

lemma unpack_onCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (B.cochainUnpack V).comp (u.onCochains k) =
      (u.cosimp.sec k).tot.comp (A.cochainUnpack U) :=
  u.cosimp.unpack_tot k

lemma onCochains_id :
    (id A).onCochains (.id U) = .id _ :=
  (onSection_congr (u := (id A).god) (u' := id A.god)
    (k := .id U) (k' := .id U) god_id (fun _ _ _ => rfl)).trans id_onSection

lemma onCochains_comp (v : B.Arrow C) (u : A.Arrow B)
    (k : Sh.Piece u.base U V) (l : Sh.Piece v.base V W) :
    (v.comp u).onCochains (k.trans l) = (v.onCochains l).comp (u.onCochains k) :=
  (onSection_congr (u := (v.comp u).god) (u' := v.god.comp u.god)
    (k := k.trans l) (k' := k.trans l) (god_comp v u)
    (fun _ _ _ => rfl)).trans (comp_onSection v.god u.god k l)

lemma onCochains_congr {u u' : A.Arrow B} {k : Sh.Piece u.base U V}
    {k' : Sh.Piece u'.base U V} (h : u = u')
    (h' : ∀ p (e : u.base p = u'.base p) x, (e ▸ k.app p x) = k'.app p x) :
    u.onCochains k = u'.onCochains k' :=
  onSection_congr (congrArg god h) h'

lemma onCochains_pre (u : A.Arrow B) (k : Sh.Piece u.base U V)
    {V' : Sh T} (i : V'.Hom V) :
    u.onCochains (k.pre i) = (B.god.res i).comp (u.onCochains k) := rfl

lemma onCochains_post (u : A.Arrow B) (k : Sh.Piece u.base U V)
    {U' : Sh S} (i : U.Hom U') :
    u.onCochains (k.post i) = (u.onCochains k).comp (A.god.res i) := rfl

lemma id_onCochains_ofHom {V : Sh S} (k : V.Hom U) :
    (id A).onCochains (.ofHom k) = A.god.res k :=
  onSection_congr god_id (fun _ _ _ => rfl)

lemma intoCochains (u : A.Arrow B) (k : Sh.Piece u.base U V) :
    (B.intoCochains V).comp (u.onSection k) =
      (u.onCochains k).comp (A.intoCochains U) :=
  (comp_onSection B.augment.arrow u k (.id V)).symm.trans
    ((onSection_congr (u' := u.god.comp A.augment.arrow)
        (k' := (Sh.Piece.id U).trans k) u.augment (fun _ _ _ => rfl)).trans
      (comp_onSection u.god A.augment.arrow (.id U) k))

@[simp] lemma rg_id : (id A).rg = .id _ := onCochains_id

lemma rg_comp (v : B.Arrow C) (u : A.Arrow B) :
    (v.comp u).rg = v.rg.comp u.rg :=
  (congrArg global (god_comp v u)).trans (global_comp ..)

lemma intoRsections (u : A.Arrow B) :
    B.intoRsections.comp u.global = u.rg.comp A.intoRsections :=
  u.intoCochains (.unit _ _)

section
variable [A.Scalar K] [B.Scalar L] {u : A.Arrow B} {σ : K →+* L}

lemma Semilinear.god (h : u.Semilinear σ) : u.god.Semilinear σ :=
  u.cosimp.semilinear_tot h.step

lemma Semilinear.onCochains (h : u.Semilinear σ) (k : Sh.Piece u.base U V) :
    (u.onCochains k).Semilinear σ :=
  h.god.onSection k

lemma Semilinear.rg (h : u.Semilinear σ) : u.rg.Semilinear σ :=
  h.onCochains _

end

variable [A.Scalar K] [B.Scalar K] {u : A.Arrow B}

lemma Linear.god (h : u.Linear K) : u.god.Linear K := h.semi.god

lemma Linear.onCochains (h : u.Linear K) (k : Sh.Piece u.base U V) :
    (u.onCochains k).Linear K := h.semi.onCochains k

lemma Linear.rg (h : u.Linear K) : u.rg.Linear K := h.semi.rg

end Arrow

namespace Hom

variable {B : CxSh S} {C : CxSh S}

def cosimp (u : A.Hom B) : A.cosimp.Hom B.cosimp where
  app := u.step
  comm := u.coface

lemma cosimp_app (u : A.Hom B) (n : ℕ) : u.cosimp.app n = u.step n := rfl

lemma cosimp_id : (id A).cosimp = .id _ :=
  Semi.Hom.ext step_id

lemma cosimp_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).cosimp = v.cosimp.comp u.cosimp :=
  Semi.Hom.ext (step_comp v u)

lemma cosimp_zero : (0 : A.Hom B).cosimp = 0 :=
  Semi.Hom.ext step_zero

lemma cosimp_add (u v : A.Hom B) :
    (u + v).cosimp = u.cosimp + v.cosimp :=
  Semi.Hom.ext (step_add u v)

lemma arrow_cosimp (u : A.Hom B) : u.cosimp.arrow = u.arrow.cosimp :=
  Semi.Arrow.ext u.arrow_step

def god (u : A.Hom B) : A.god.Hom B.god := u.cosimp.tot

@[simp] lemma god_id : (id A).god = .id _ :=
  (congrArg Semi.Hom.tot cosimp_id).trans Semi.Hom.tot_id

lemma god_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).god = v.god.comp u.god :=
  (congrArg Semi.Hom.tot (cosimp_comp v u)).trans (Semi.Hom.tot_comp _ _)

@[simp] lemma god_zero : (0 : A.Hom B).god = 0 :=
  (congrArg Semi.Hom.tot cosimp_zero).trans Semi.Hom.tot_zero

lemma god_add (u v : A.Hom B) : (u + v).god = u.god + v.god :=
  (congrArg Semi.Hom.tot (cosimp_add u v)).trans (Semi.Hom.tot_add _ _)

def godAdd : A.Hom B →+ A.god.Hom B.god :=
  ⟨⟨god, god_zero⟩, god_add⟩

lemma arrow_god (u : A.Hom B) : u.god.arrow = u.arrow.god :=
  u.cosimp.arrow_tot.trans (congrArg Semi.Arrow.tot u.arrow_cosimp)

lemma godProj_god (u : A.Hom B) (p : S.pt) :
    (B.godProj p).comp (u.god.app p) =
      (u.cosimp.stalk p).tot.comp (A.godProj p) :=
  u.cosimp.proj_tot p

lemma augment (u : A.Hom B) :
    B.augment.comp u = u.god.comp A.augment :=
  u.cosimp.map_aug A.isAug_coact B.isAug_coact u (coact_naturality u)

def onCochains (u : A.Hom B) (U : Sh S) : A.cochains U ⟶ₖ B.cochains U :=
  u.god.onSection U

def rg (u : A.Hom B) : A.Rsections ⟶ₖ B.Rsections :=
  u.onCochains (Sh.const S Unit)

lemma unpack_onCochains (u : A.Hom B) (U : Sh S) :
    (B.cochainUnpack U).comp (u.onCochains U) =
      (u.cosimp.sec U).tot.comp (A.cochainUnpack U) :=
  u.cosimp.unpack_tot U

@[simp] lemma onCochains_id (U : Sh S) :
    (id A).onCochains U = .id _ := by
  rw [onCochains, god_id]
  rfl

lemma onCochains_comp (v : B.Hom C) (u : A.Hom B) (U : Sh S) :
    (v.comp u).onCochains U = (v.onCochains U).comp (u.onCochains U) := by
  rw [onCochains, god_comp]
  rfl

@[simp] lemma onCochains_zero (U : Sh S) :
    (0 : A.Hom B).onCochains U = 0 := by
  rw [onCochains, god_zero]
  rfl

lemma onCochains_add (u v : A.Hom B) (U : Sh S) :
    (u+v).onCochains U = u.onCochains U + v.onCochains U := by
  rw [onCochains, god_add]
  rfl

def onCochainsAdd (U : Sh S) : A.Hom B →+ (A.cochains U ⟶ₖ B.cochains U) :=
  ⟨⟨fun u => u.onCochains U, onCochains_zero U⟩, fun u v => onCochains_add u v U⟩

lemma onCochains_res (u : A.Hom B) {U : Sh S} {V : Sh S} (k : V.Hom U) :
    (u.onCochains V).comp (A.god.res k) =
      (B.god.res k).comp (u.onCochains U) := rfl

lemma onCochains_arrow (u : A.Hom B) (U : Sh S) :
    u.arrow.onCochains (.id U) = u.onCochains U :=
  Arrow.onSection_congr (u := u.arrow.god) (u' := u.god.arrow) (k := .id U) (k' := .id U)
    u.arrow_god.symm (fun _ _ _ => rfl)

lemma intoCochains (u : A.Hom B) (U : Sh S) :
    (B.intoCochains U).comp (u.onSection U) =
      (u.onCochains U).comp (A.intoCochains U) :=
  congrArg (fun f => f.onSection U) u.augment

@[simp] lemma rg_id : (id A).rg = .id _ := onCochains_id _

lemma rg_comp (v : B.Hom C) (u : A.Hom B) :
    (v.comp u).rg = v.rg.comp u.rg :=
  onCochains_comp v u _

@[simp] lemma rg_zero : (0 : A.Hom B).rg = 0 := onCochains_zero _

lemma rg_add (u v : A.Hom B) : (u+v).rg = u.rg + v.rg :=
  onCochains_add u v _

def rgAdd : A.Hom B →+ (A.Rsections ⟶ₖ B.Rsections) :=
  onCochainsAdd _

lemma rg_arrow (u : A.Hom B) : u.arrow.rg = u.rg :=
  u.onCochains_arrow _

lemma intoRsections (u : A.Hom B) :
    B.intoRsections.comp (u.onSection (Sh.const S Unit)) =
      u.rg.comp A.intoRsections :=
  u.intoCochains _

section
variable [A.Scalar K] [B.Scalar L] {u : A.Hom B} {σ : K →+* L}

lemma Semilinear.god (h : u.Semilinear σ) : u.god.Semilinear σ :=
  u.cosimp.semilinear_tot h.step

lemma Semilinear.onCochains (h : u.Semilinear σ) (U : Sh S) :
    (u.onCochains U).Semilinear σ :=
  h.god.onSection U

lemma Semilinear.rg (h : u.Semilinear σ) : u.rg.Semilinear σ :=
  h.onCochains _

end

variable [A.Scalar K] [B.Scalar K] {u : A.Hom B}

lemma Linear.god (h : u.Linear K) : u.god.Linear K := h.semi.god

lemma Linear.onCochains (h : u.Linear K) (U : Sh S) :
    (u.onCochains U).Linear K := h.semi.onCochains U

lemma Linear.rg (h : u.Linear K) : u.rg.Linear K := h.semi.rg

end Hom

section
variable (A) [A.Scalar K]

lemma step_smulMap (r : K) (n : ℕ) : (A.smulMap r).step n = (A.step n).smulMap r := rfl

lemma god_smulMap (r : K) : (A.smulMap r).god = A.god.smulMap r := by
  refine A.cosimp.tower.hom_ext fun p => ?_
  change (A.godProj p).comp _ = _
  rw [Hom.godProj_god]
  exact Cx.Hom.ext fun i x => (A.godProj_linear p i r x).symm

lemma onCochains_smulMap (r : K) (U : Sh S) :
    (A.smulMap r).onCochains U = (A.cochains U).smulMap r := by
  rw [Hom.onCochains, A.god_smulMap]
  rfl

lemma rg_smulMap (r : K) :
    (A.smulMap r).rg = A.Rsections.smulMap r :=
  A.onCochains_smulMap _ _

end

/-! ### Some predicates for cohomology -/

/-- Termwise boundedness condition. -/
def IsGE (A : CxSh S) (b : ℤ) : Prop :=
  ∀ p, (A.stalk p).IsGE b

def BoundedBelow (A : CxSh S) : Prop :=
  ∃ b, A.IsGE b

lemma IsGE.boundedBelow {b : ℤ} (h : A.IsGE b) : A.BoundedBelow := ⟨b,h⟩

lemma IsGE.sectionCx {b : ℤ} (h : A.IsGE b) (U : Sh S) :
    (A.sectionCx U).IsGE b :=
  fun i hi => ⟨fun _ _ => section_ext fun p _ => (h p i hi).elim _ _⟩

/-- Short exact sequence of complexes. -/
def ShortExact {B : CxSh S} {C : CxSh S} (f : A.Hom B) (g : B.Hom C) : Prop :=
  ∀ p, Cx.ShortExact (f.app p) (g.app p)

end OAI.NumberTheory.Transcendence.CxSh
