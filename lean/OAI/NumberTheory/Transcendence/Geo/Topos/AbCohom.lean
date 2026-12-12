module

public import OAI.NumberTheory.Transcendence.Geo.Topos.SingleColumns

/-!
# Cohomology of abelian sheaves

`A.HOn U i`, `A.H i`: Godement cohomology (single at 0) on U or
globally, for an abelian sheaf A. Maps of coefficients and domains,
action by scalars. Degree zero as sections.

The cohomology in this file is indexed by ℤ (and vanishes for negative
indices). For shifted and exact-sequence APIs see `AbShift` and `AbLES`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.AbSh
open Function

variable {S : Site} {T : Site} {R : Site}
variable {K : Type*} {L : Type*} [Ring K] [Ring L] {σ : K →+* L}
variable {U : Sh S} {V : Sh T} {W : Sh R} {U' : Sh S} {U'' : Sh S}
variable {A : AbSh S} {B : AbSh T} {C : AbSh R} {A' : AbSh S} {A'' : AbSh S}
variable {m i j : ℤ}

abbrev HOn (A : AbSh S) (U : Sh S) (i : ℤ) : AddCommGrpCat :=
  ((A.single 0).cochains U).H i

abbrev H (A : AbSh S) (i : ℤ) : AddCommGrpCat :=
  A.HOn (Sh.const S Unit) i

example [A.Scalar K] : Module K (A.HOn U i) := inferInstance

def resH (A : AbSh S) (k : U'.Hom U) (i : ℤ) : A.HOn U i →+ A.HOn U' i :=
  ((A.single 0).god.res k).H i

@[simp] lemma resH_id (i : ℤ) : A.resH U.sheets.id i = .id _ :=
  Cx.Hom.id_H i

lemma resH_comp (A : AbSh S) (l : U'.Hom U) (k : U''.Hom U') (i : ℤ) :
    A.resH (l.comp k) i = (A.resH k i).comp (A.resH l i) :=
  Cx.Hom.comp_H ((A.single 0).god.res k) ((A.single 0).god.res l) i

@[simp] lemma resH_smul [A.Scalar K] (k : U'.Hom U) (i : ℤ) (r : K) (x) :
    A.resH k i (r • x) = r • A.resH k i x :=
  ((A.single 0).god.res_linear k).H_smul r x

namespace Arrow

def HOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →+ B.HOn V i :=
  ((f.single 0).onCochains k).H i

def H (f : A.Arrow B) (i : ℤ) : A.H i →+ B.H i :=
  f.HOn (.unit _ _) i

@[simp] lemma id_HOn (i : ℤ) : (id A).HOn (.id U) i = .id _ := by
  change ((CxSh.Arrow.id (A.single 0)).onCochains (.id U)).H i = _
  rw [CxSh.Arrow.onCochains_id, Cx.Hom.id_H]

@[simp] lemma id_H (i : ℤ) : (id A).H i = .id _ := id_HOn i

lemma comp_HOn (g : B.Arrow C) (f : A.Arrow B)
    (k : Sh.Piece f.base U V) (l : Sh.Piece g.base V W) (i : ℤ) :
    (g.comp f).HOn (k.trans l) i = (g.HOn l i).comp (f.HOn k i) :=
  (congrArg (fun u => u.H i)
    ((g.single 0).onCochains_comp (f.single 0) k l)).trans (Cx.Hom.comp_H ..)

lemma comp_H (g : B.Arrow C) (f : A.Arrow B) (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  g.comp_HOn f (.unit _ _) (.unit _ _) i

lemma HOn_congr {f f' : A.Arrow B} {k : Sh.Piece f.base U V}
    {k' : Sh.Piece f'.base U V} (h : f = f')
    (hk : ∀ p (e : f.base p = f'.base p) x, e ▸ k.app p x = k'.app p x) (i : ℤ) :
    f.HOn k i = f'.HOn k' i :=
  congrArg (fun u => u.H i)
    (CxSh.Arrow.onCochains_congr (congrArg (single 0) h) hk)

lemma id_HOn_ofHom (l : U'.Hom U) (i : ℤ) :
    (id A).HOn (.ofHom l) i = A.resH l i :=
  congrArg (fun u => u.H i) (CxSh.Arrow.id_onCochains_ofHom (A := A.single 0) l)

lemma HOn_pre {V' : Sh T} (f : A.Arrow B) (k : Sh.Piece f.base U V)
    (l : V'.Hom V) (i : ℤ) :
    f.HOn (k.pre l) i = (B.resH l i).comp (f.HOn k i) :=
  Cx.Hom.comp_H ((B.single 0).god.res l) ((f.single 0).onCochains k) i

lemma HOn_post (f : A.Arrow B) (k : Sh.Piece f.base U V)
    (l : U.Hom U') (i : ℤ) :
    f.HOn (k.post l) i = (f.HOn k i).comp (A.resH l i) :=
  Cx.Hom.comp_H ((f.single 0).onCochains k) ((A.single 0).god.res l) i

section
variable [A.Scalar K] [B.Scalar L] {f : A.Arrow B}
variable (h : f.Semilinear σ)
include h

lemma Semilinear.HOn_smul (k : Sh.Piece f.base U V) (i : ℤ) (r : K) (x) :
    f.HOn k i (r • x) = σ r • f.HOn k i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HOnLinear (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →ₛₗ[σ] B.HOn V i :=
  ⟨f.HOn k i, h.HOn_smul k i⟩

@[simp] lemma Semilinear.HOnLinear_apply (k : Sh.Piece f.base U V) (i : ℤ) (x) :
    h.HOnLinear k i x = f.HOn k i x := rfl

lemma Semilinear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = σ r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HLinear (i : ℤ) :
    A.H i →ₛₗ[σ] B.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Semilinear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

section
variable [A.Scalar K] [B.Scalar K] {f : A.Arrow B}
variable (h : f.Linear K)
include h

lemma Linear.HOn_smul (k : Sh.Piece f.base U V) (i : ℤ) (r : K) (x) :
    f.HOn k i (r • x) = r • f.HOn k i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HOnLinear (k : Sh.Piece f.base U V) (i : ℤ) :
    A.HOn U i →ₗ[K] B.HOn V i :=
  ⟨f.HOn k i, h.HOn_smul k i⟩

@[simp] lemma Linear.HOnLinear_apply (k : Sh.Piece f.base U V) (i : ℤ) (x) :
    h.HOnLinear k i x = f.HOn k i x := rfl

lemma Linear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HLinear (i : ℤ) :
    A.H i →ₗ[K] B.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Linear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

end Arrow

namespace Hom

def HOn (f : A.Hom A') (U : Sh S) (i : ℤ) : A.HOn U i →+ A'.HOn U i :=
  ((f.single 0).onCochains U).H i

def H (f : A.Hom A') (i : ℤ) : A.H i →+ A'.H i :=
  f.HOn (Sh.const S Unit) i

lemma arrow_HOn (f : A.Hom A') (U : Sh S) (i : ℤ) :
    f.arrow.HOn (.id U) i = f.HOn U i :=
  congrArg (fun u => u.H i) ((f.single 0).onCochains_arrow U)

lemma arrow_H (f : A.Hom A') (i : ℤ) : f.arrow.H i = f.H i :=
  f.arrow_HOn _ i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id A).HOn U i = .id _ := by
  rw [HOn, single_id, CxSh.Hom.onCochains_id, Cx.Hom.id_H]

@[simp] lemma id_H (i : ℤ) : (id A).H i = .id _ := id_HOn _ i

lemma comp_HOn (g : A'.Hom A'') (f : A.Hom A') (U : Sh S) (i : ℤ) :
    (g.comp f).HOn U i = (g.HOn U i).comp (f.HOn U i) := by
  rw [HOn, single_comp, CxSh.Hom.onCochains_comp, Cx.Hom.comp_H]; rfl

lemma comp_H (g : A'.Hom A'') (f : A.Hom A') (i : ℤ) :
    (g.comp f).H i = (g.H i).comp (f.H i) :=
  comp_HOn g f _ i

lemma HOn_res (f : A.Hom A') (l : U'.Hom U) (i : ℤ) :
    (f.HOn U' i).comp (A.resH l i) = (A'.resH l i).comp (f.HOn U i) := by
  unfold HOn resH
  rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H, CxSh.Hom.onCochains_res]

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : A.Hom A').HOn U i = 0 := by
  rw [HOn, single_zero, CxSh.Hom.onCochains_zero, Cx.Hom.zero_H]

@[simp] lemma zero_H (i : ℤ) : (0 : A.Hom A').H i = 0 := zero_HOn _ i

lemma add_HOn (f g : A.Hom A') (U : Sh S) (i : ℤ) :
    (f+g).HOn U i = f.HOn U i + g.HOn U i := by
  rw [HOn, single_add, CxSh.Hom.onCochains_add, Cx.Hom.add_H]; rfl

lemma add_H (f g : A.Hom A') (i : ℤ) : (f+g).H i = f.H i + g.H i :=
  add_HOn f g _ i

def HOnAdd (U : Sh S) (i : ℤ) : A.Hom A' →+ (A.HOn U i →+ A'.HOn U i) :=
  ⟨⟨fun f => f.HOn U i, zero_HOn U i⟩, fun f g => add_HOn f g U i⟩

def HAdd (i : ℤ) : A.Hom A' →+ (A.H i →+ A'.H i) :=
  HOnAdd _ i

section
variable [A.Scalar K] [A'.Scalar L] {f : A.Hom A'}
variable (h : f.Semilinear σ)
include h

lemma Semilinear.HOn_smul (U : Sh S) (i : ℤ) (r : K) (x) :
    f.HOn U i (r • x) = σ r • f.HOn U i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HOnLinear (U : Sh S) (i : ℤ) :
    A.HOn U i →ₛₗ[σ] A'.HOn U i :=
  ⟨f.HOn U i, h.HOn_smul U i⟩

@[simp] lemma Semilinear.HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    h.HOnLinear U i x = f.HOn U i x := rfl

lemma Semilinear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = σ r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Semilinear.HLinear (i : ℤ) :
    A.H i →ₛₗ[σ] A'.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Semilinear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

section
variable [A.Scalar K] [A'.Scalar K] {f : A.Hom A'}
variable (h : f.Linear K)
include h

lemma Linear.HOn_smul (U : Sh S) (i : ℤ) (r : K) (x) :
    f.HOn U i (r • x) = r • f.HOn U i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HOnLinear (U : Sh S) (i : ℤ) :
    A.HOn U i →ₗ[K] A'.HOn U i :=
  ⟨f.HOn U i, h.HOn_smul U i⟩

@[simp] lemma Linear.HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    h.HOnLinear U i x = f.HOn U i x := rfl

lemma Linear.H_smul (i : ℤ) (r : K) (x) :
    f.H i (r • x) = r • f.H i x :=
  ((h.single 0).onCochains _).H_smul r x

def Linear.HLinear (i : ℤ) :
    A.H i →ₗ[K] A'.H i :=
  ⟨f.H i, h.H_smul i⟩

@[simp] lemma Linear.HLinear_apply (i : ℤ) (x) :
    h.HLinear i x = f.H i x := rfl

end

end Hom

/-! ## Scalars -/

variable (A)

def smulMap [A.Scalar K] (r : K) : A.Hom A where
  app _ := {
    toFun := (r • ·)
    map_zero' := smul_zero _
    map_add' := smul_add r
  }
  map := A.sheets.map_scalar r

@[simp] lemma smulMap_app [A.Scalar K] (r : K) (p x) :
    (A.smulMap r).app p x = r • x := rfl

lemma single_smulMap [A.Scalar K] (r : K) (m : ℤ) :
    (A.smulMap r).single m = (A.single m).smulMap r := rfl

@[simp] lemma smulMap_HOn [A.Scalar K] (r : K) (U : Sh S) (i : ℤ) (x) :
    (A.smulMap r).HOn U i x = r • x := by
  rw [Hom.HOn, single_smulMap, CxSh.onCochains_smulMap, Cx.smulMap_H_apply]

@[simp] lemma smulMap_H [A.Scalar K] (r : K) (i : ℤ) (x) :
    (A.smulMap r).H i x = r • x :=
  A.smulMap_HOn r _ i x

lemma isScalarTower_HOn [A.Scalar K] [A.Scalar L] [SMul K L]
    [∀ p, IsScalarTower K L (A.stalk p)] (U : Sh S) (i : ℤ) :
    IsScalarTower K L (A.HOn U i) where
  smul_assoc r s x := by
    have h : A.smulMap (r • s) = (A.smulMap r).comp (A.smulMap s) := by
      ext
      exact smul_assoc ..
    rw [← smulMap_HOn, h, Hom.comp_HOn, AddMonoidHom.comp_apply, smulMap_HOn, smulMap_HOn]

lemma smulComm_HOn [A.Scalar K] [A.Scalar L]
    [∀ p, SMulCommClass K L (A.stalk p)] (U : Sh S) (i : ℤ) :
    SMulCommClass K L (A.HOn U i) where
  smul_comm r s x := by
    have h : (A.smulMap r).comp (A.smulMap s) = (A.smulMap s).comp (A.smulMap r) := by
      ext
      exact smul_comm ..
    have e := congrArg (fun f => f.HOn U i x) h
    simpa only [Hom.comp_HOn, AddMonoidHom.comp_apply, smulMap_HOn] using e

/-! ## Negative degrees; acyclicity -/

lemma single_H_subsingleton (U : Sh S) (h : i < m) :
    Subsingleton (((A.single m).cochains U).H i) := by
  have := (A.asSingle m).subsingleton U h
  infer_instance

lemma HOn_neg (U : Sh S) (h : i < 0) : Subsingleton (A.HOn U i) :=
  A.single_H_subsingleton U h

lemma H_neg (h : i < 0) : Subsingleton (A.H i) := A.HOn_neg _ h

/-- Positive cohomology vanishes. -/
def AcyclicOn (U : Sh S) : Prop := ∀ i > 0, Subsingleton (A.HOn U i)

abbrev Acyclic := A.AcyclicOn (Sh.const S Unit)

lemma AcyclicOn.subsingleton {A : AbSh S} (ha : A.AcyclicOn U) (h : i ≠ 0) :
    Subsingleton (A.HOn U i) :=
  (lt_or_gt_of_ne h).elim (A.HOn_neg _) (ha _)

/-! ## Sections in a single degree -/

lemma cycle_single_section (U : Sh S) (m : ℤ) (s : ((A.single m).sectionCx U).E m) :
    ((A.single m).sectionCx U).Cycle s := rfl

def singleSections (U : Sh S) (m : ℤ) :
    Cx.single m (A.SectionsOn U) ⟶ₖ (A.single m).sectionCx U :=
  Cx.single.desc ((single.mk m A).onSection U) (fun _ => A.cycle_single_section U m _)

lemma singleSections_f (U : Sh S) (m : ℤ) :
    (A.singleSections U m).f m = ((single.mk m A).onSection U).comp Cx.single.val :=
  Cx.single.desc_f ..

lemma singleSections_bijective (U : Sh S) (m i : ℤ) :
    Bijective ((A.singleSections U m).f i) := by
  by_cases h : i = m
  · subst i
    rw [singleSections_f]
    exact bijective_iff_has_inverse.mpr
      ⟨(Cx.single.mk m).comp ((single.val m A m).onSection U), fun _ => rfl, fun _ => rfl⟩
  · exact ⟨fun _ _ _ => (Cx.single.subsingleton h).allEq ..,
      fun _ => ⟨0,CxSh.section_ext fun _ _ => (Cx.single.subsingleton h).allEq ..⟩⟩

lemma singleSections_linear [A.Scalar K] (U : Sh S) (m : ℤ) :
    (A.singleSections U m).Linear K :=
  single.semilinear_desc (σ := RingHom.id K) _ (fun _ _ => rfl)

variable {A}

lemma Arrow.singleSections (f : A.Arrow B) (k : Sh.Piece f.base U V) (m : ℤ) :
    ((f.single m).onSection k).comp (A.singleSections U m) =
      (B.singleSections V m).comp (Cx.single.map m (f.onSection k)) := by
  refine Cx.single.desc_ext fun s => ?_
  rw [Cx.Hom.comp_f, Cx.Hom.comp_f, singleSections_f, singleSections_f]
  rfl

lemma Hom.singleSections (f : A.Hom A') (U : Sh S) (m : ℤ) :
    ((f.single m).onSection U).comp (A.singleSections U m) =
      (A'.singleSections U m).comp (Cx.single.map m (f.onSection U)) :=
  f.arrow.singleSections (.id U) m

variable (A)

lemma singleSections_res (l : U'.Hom U) (m : ℤ) :
    ((A.single m).res l).comp (A.singleSections U m) =
      (A.singleSections U' m).comp (Cx.single.map m (A.res l)) :=
  (Arrow.id A).singleSections (.ofHom l) m

def sectionClassOn (U : Sh S) (m : ℤ) :
    A.SectionsOn U →+ ((A.single m).cochains U).H m :=
  (((A.single m).intoCochains U).H m).comp
    (((A.singleSections U m).H m).comp
      (Cx.single.HEquiv m _).symm.toAddMonoidHom)

def sectionEquivOn (U : Sh S) (m : ℤ) :
    A.SectionsOn U ≃+ ((A.single m).cochains U).H m :=
  AddEquiv.ofBijective (A.sectionClassOn U m)
    ((CxSh.intoCochains_bijective_H (single.isGE A m) U).comp
      (((A.singleSections U m).qiso_of_bijective (A.singleSections_bijective U m) m).comp
        (Cx.single.HEquiv m _).symm.bijective))

-- `Sh.const` is semireducible.
attribute [local implicit_reducible] Sh.const

def sectionEquiv (m : ℤ) :
    A.Sections ≃+ (A.single m).Rsections.H m :=
  A.sectionEquivOn (Sh.const S Unit) m

def hZeroOn (U : Sh S) : A.SectionsOn U ≃+ A.HOn U 0 :=
  A.sectionEquivOn U 0

def hZero : A.Sections ≃+ A.H 0 :=
  A.hZeroOn (Sh.const S Unit)

lemma sectionEquivOn_apply (U : Sh S) (m : ℤ) (s) :
    A.sectionEquivOn U m s =
      ((A.single m).cochains U).cl
        (((A.single m).intoCochains U).f m ((single.mk m A).onSection U s)) := by
  change ((A.single m).intoCochains U).H m (((A.singleSections U m).H m)
    ((Cx.single.HEquiv m _).symm s)) = _
  rw [Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (by exact rfl),
    singleSections_f, Cx.Hom.H_cl _ (A.cycle_single_section ..)]
  rfl

lemma sectionEquivOn_res (l : U'.Hom U) (m : ℤ) (s) :
    ((A.single m).god.res l).H m (A.sectionEquivOn U m s) =
      A.sectionEquivOn U' m (A.res l s) := by
  rw [sectionEquivOn_apply, sectionEquivOn_apply,
    Cx.Hom.H_cl _ ((A.cycle_single_section ..).map _)]
  rfl

variable {A}

lemma Arrow.sectionEquivOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (m : ℤ) (s) :
    ((f.single m).onCochains k).H m (A.sectionEquivOn U m s) =
      B.sectionEquivOn V m (f.onSection k s) := by
  rw [sectionEquivOn_apply, sectionEquivOn_apply,
    Cx.Hom.H_cl _ ((A.cycle_single_section ..).map _)]
  exact congrArg _ (Cx.Hom.congr_f ((f.single m).intoCochains k).symm _)

lemma Arrow.sectionEquiv (f : A.Arrow B) (m : ℤ) (s) :
    (f.single m).rg.H m (A.sectionEquiv m s) =
      B.sectionEquiv m (f.onSection (.unit _ (Sh.const T Unit)) s) :=
  f.sectionEquivOn (.unit _ (Sh.const T Unit)) m s

lemma Hom.sectionEquivOn (f : A.Hom A') (U : Sh S) (m : ℤ) (s) :
    ((f.single m).onCochains U).H m (A.sectionEquivOn U m s) =
      A'.sectionEquivOn U m (f.onSection U s) := by
  rw [← CxSh.Hom.onCochains_arrow]
  exact f.arrow.sectionEquivOn (.id U) m s

lemma Hom.sectionEquiv (f : A.Hom A') (m : ℤ) (s) :
    (f.single m).rg.H m (A.sectionEquiv m s) =
      A'.sectionEquiv m (f.onSection (Sh.const S Unit) s) :=
  f.sectionEquivOn (Sh.const S Unit) m s

lemma Arrow.HOn_hZeroOn (f : A.Arrow B) (k : Sh.Piece f.base U V) (s) :
    f.HOn k 0 (A.hZeroOn U s) = B.hZeroOn V (f.onSection k s) :=
  f.sectionEquivOn k 0 s

lemma Arrow.H_hZero (f : A.Arrow B) (s) :
    f.H 0 (A.hZero s) = B.hZero (f.onSection (.unit _ (Sh.const T Unit)) s) :=
  f.sectionEquiv 0 s

lemma Hom.HOn_hZeroOn (f : A.Hom A') (U : Sh S) (s) :
    f.HOn U 0 (A.hZeroOn U s) = A'.hZeroOn U (f.onSection U s) :=
  f.sectionEquivOn U 0 s

lemma Hom.H_hZero (f : A.Hom A') (s) :
    f.H 0 (A.hZero s) = A'.hZero (f.onSection (Sh.const S Unit) s) :=
  f.sectionEquiv 0 s

variable (A)

lemma resH_hZeroOn (l : U'.Hom U) (s) :
    A.resH l 0 (A.hZeroOn U s) = A.hZeroOn U' (A.res l s) :=
  A.sectionEquivOn_res l 0 s

section
variable [A.Scalar K]

@[simp] lemma sectionEquivOn_smul (U : Sh S) (m : ℤ) (r : K) (s) :
    A.sectionEquivOn U m (r • s) = r • A.sectionEquivOn U m s := by
  have h := (A.smulMap r).sectionEquivOn U m s
  rw [single_smulMap, CxSh.onCochains_smulMap, Cx.smulMap_H_apply] at h
  exact h.symm

@[simp] lemma sectionEquiv_smul (m : ℤ) (r : K) (s) :
    A.sectionEquiv m (r • s) = r • A.sectionEquiv m s :=
  A.sectionEquivOn_smul (Sh.const S Unit) m r s

@[simp] lemma hZeroOn_smul (U : Sh S) (r : K) (s) :
    A.hZeroOn U (r • s) = r • A.hZeroOn U s :=
  A.sectionEquivOn_smul U 0 r s

@[simp] lemma hZero_smul (r : K) (s) : A.hZero (r • s) = r • A.hZero s :=
  A.sectionEquiv_smul 0 r s

variable (K)

def hZeroOnLinear (U : Sh S) : A.SectionsOn U ≃ₗ[K] A.HOn U 0 :=
  { A.hZeroOn U with map_smul' := A.hZeroOn_smul U }

def hZeroLinear : A.Sections ≃ₗ[K] A.H 0 :=
  { A.hZero with map_smul' := A.hZero_smul }

end
end OAI.NumberTheory.Transcendence.AbSh
