module

public import OAI.NumberTheory.Transcendence.Geo.QC.Affine
public import OAI.NumberTheory.Transcendence.Geo.Topos.FromSections
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.OpenMV
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Finite Čech descent

For an ordered finite open cover acyclic on all nonempty-indexed
intersections, identify sheaf cohomology with the cohomology of
an explicit Čech complex, using cube cells and derived
Mayer–Vietoris. The identification `Good.equiv` is functorial
for maps of sheaves and spaces compatible with the covers.
We also develop more concrete tools for calculations:

* The last term is just sections on the total intersection; we
  call the class map to top sheaf cohomology `residue`.
* Given an operation `Along` for mapping localized sections
  (on the intersection with one fixed cover member) back to
  sections, the resulting Čech endomorphism kills higher cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Cech
open CategoryTheory Opposite

universe u v w
variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

section
variable [LinearOrder ι] [Fintype ι]
  (P : (Cube ι)ᵒᵖ ⥤ Cx.{u}) {Q : (Cube ι)ᵒᵖ ⥤ Cx.{v}}

/-- Čech augmentation. -/
def aug : P.obj (op Cube.empty) ⟶ₖ (Cube.punctBase ι).coh P :=
  (Cell.pull P (Cube.augBase ι)).comp (Cell.cohSingleIso P _).inv

lemma qiso_aug (h : ((Cube.baseCell ι).coh P).Acyclic) : (aug P).Qiso :=
  ((Cube.qiso_pull_augBase P).mpr h).comp (Cx.iso_qiso (Cell.cohSingleIso P _).symm)


variable {P}
lemma aug_nat (f : Cx.NatX P Q) :
    ((Cube.punctBase ι).cohNat f).comp (aug P) =
      (aug Q).comp (f.app (op Cube.empty)) := by
  unfold aug
  rw [← Cx.Hom.comp_assoc, ← Cell.cohNat_naturality, Cx.Hom.comp_assoc, Cx.Hom.comp_assoc]
  congr 1
  ext n x a q
  by_cases h : q = n
  · subst q
    simp
  · rw [Cell.Cochain.supp, Cell.Cochain.supp] <;> simpa using h

end

variable (U : ι → Opens X) (V : ι → Opens Y)

/-- Intersection of charts. -/
def inter (s : Finset ι) : Opens X := (Cube.opens U).obj (op s)
abbrev chart (s : Finset ι) := (TopSite X).yon (inter U s)

@[simp] lemma inter_empty : inter U ∅ = ⊤ := Cube.opens_empty U
@[simp] lemma inter_singleton (i : ι) : inter U {i} = U i := Cube.opens_one U i

lemma anti_inter : Antitone (inter U) :=
  fun _ _ h => leOfHom ((Cube.opens U).map (homOfLE h).op)

lemma mem_inter {s : Finset ι} {x : X} :
    x ∈ inter U s ↔ ∀ i ∈ s, x ∈ U i := by
  classical
  simp only [inter, Cube.opens_obj, unop_op, ← Finset.inf_eq_iInf]
  induction s using Finset.induction_on <;> simp [*]

def Over (f : Geom (TopSite Y) (TopSite X)) : Prop :=
  ∀ i, V i ≤ f.invOpen (U i)

lemma Over.inter {U : ι → Opens X} {V : ι → Opens Y}
    {f : Geom (TopSite Y) (TopSite X)} (h : Over U V f) (s : Finset ι) :
    inter V s ≤ f.invOpen (inter U s) :=
  fun _ hx => (mem_inter _).mpr fun i hi => h i ((mem_inter _).mp hx i hi)

section
variable (A : CxSh (TopSite X)) {B : CxSh (TopSite Y)}

@[implicit_reducible] def derivedOpens : (Opens X)ᵒᵖ ⥤ Cx where
  obj W := A.openCx W.unop
  map f := A.resOpen (leOfHom f.unop)
  map_id _ := A.resOpen_refl _
  map_comp _ _ := rfl

abbrev derivedDiagram := (Cube.opens U).op ⋙ derivedOpens A

variable {U V A}
def derivedMap (u : A.Arrow B) (h : Over U V u.base) :
    Cx.NatX (derivedDiagram U A) (derivedDiagram V B) where
  app s := u.onOpen (h.inter s.unop.unop)
  naturality _ := rfl


variable [LinearOrder ι] [Fintype ι] (U A)

def derivedAug : A.Rsections ⟶ₖ (Cube.punctBase ι).coh (derivedDiagram U A) :=
  (aug _).comp (A.topRes (inter U ∅))

lemma qiso_derivedAug (h : (⨆ i, U i) = ⊤) :
    (derivedAug U A).Qiso := by
  refine (qiso_aug (derivedDiagram U A) ?_).comp ?_
  · exact Cube.acyclic_opens U (derivedOpens A) h (fun _ _ => A.cart_sup ..) A.vanishes_bot
  · change (A.topRes (inter U ∅)).Qiso
    rw [inter_empty]
    exact A.topRes_qiso

variable {U A}

lemma derivedAug_nat (u : A.Arrow B) (h : Over U V u.base) :
    ((Cube.punctBase ι).cohNat (derivedMap u h)).comp (derivedAug U A) =
      (derivedAug V B).comp u.rg := by
  erw [derivedAug, derivedAug, ← Cx.Hom.comp_assoc, aug_nat]
  rfl

end

variable (F : AbSh (TopSite X)) {G : AbSh (TopSite Y)}

abbrev Sec (s : Finset ι) := F.SectionsOn (chart U s)

def res {s t : Finset ι} (h : s ⊆ t) : Sec U F s →+ Sec U F t :=
  F.res ((TopSite X).yonMap (homOfLE (anti_inter U h)))

@[implicit_reducible]
def diag : (Cube ι)ᵒᵖ ⥤ Cx where
  obj s := Cx.single 0 (Sec U F s.unop.unop)
  map f := Cx.single.map 0 (res U F (Cube.subset f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl


def compareNat : Cx.NatX (diag U F) (derivedDiagram U (F.single 0)) where
  app _ := F.fromSectionsOn 0 (.id _)
  naturality f := by
    have e := (AbSh.Arrow.id F).fromSectionsOn (.ofHom
      ((TopSite X).yonMap (homOfLE (anti_inter U (Cube.subset f.unop))))) 0 (.id _)
    erw [CxSh.Arrow.id_onCochains_ofHom] at e
    exact e

structure Good : Prop where
  cover : (⨆ i, U i) = ⊤
  acyclic (s : Finset ι) (hs : s.Nonempty) : F.AcyclicOn (chart U s)

variable {U V F}

def secMap (u : F.Arrow G) (h : Over U V u.base) (s : Finset ι) :
    Sec U F s →+ Sec V G s :=
  u.onSection (u.base.pieceLE (h.inter s))

def diagMap (u : F.Arrow G) (h : Over U V u.base) :
    Cx.NatX (diag U F) (diag V G) where
  app s := Cx.single.map 0 (secMap u h s.unop.unop)
  naturality _ := rfl

lemma compareNat_nat (u : F.Arrow G) (h : Over U V u.base) :
    (derivedMap (u.single 0) h).comp (compareNat U F) =
      (compareNat V G).comp (diagMap u h) := by
  ext s : 1
  exact u.fromSectionsOn (u.base.pieceLE (h.inter _)) 0 (.id _)


variable [LinearOrder ι] [Fintype ι] (U F)

/-- Finite ordered Čech complex of sections. -/
abbrev cech := (Cube.punctBase ι).coh (diag U F)

def compare : cech U F ⟶ₖ (Cube.punctBase ι).coh (derivedDiagram U (F.single 0)) :=
  (Cube.punctBase ι).cohNat (compareNat U F)

variable {U F}

def map (u : F.Arrow G) (h : Over U V u.base) : cech U F ⟶ₖ cech V G :=
  (Cube.punctBase ι).cohNat (diagMap u h)

lemma compare_nat (u : F.Arrow G) (h : Over U V u.base) :
    ((Cube.punctBase ι).cohNat (derivedMap (u.single 0) h)).comp (compare U F) =
      (compare V G).comp (map u h) := by
  rw [map, compare, compare, ← Cell.cohNat_comp, ← Cell.cohNat_comp, compareNat_nat]

namespace Good
variable (hf : Good U F) (hg : Good V G)

include hf in
lemma qiso_compare : (compare U F).Qiso := by
  refine Cell.qiso_cohNat _ fun s =>
    (F.qiso_fromSectionsOn_iff (.id _)).mpr ⟨hf.acyclic _ s.2, bijective_id⟩

/-- The natural Čech–sheaf cohomology identification. -/
def equiv (n : ℤ) : (cech U F).H n ≃+ F.H n :=
  (AddEquiv.ofBijective _ (hf.qiso_compare n)).trans
    (AddEquiv.ofBijective _ (qiso_derivedAug U _ hf.cover n)).symm

lemma derivedAug_equiv {n : ℤ} (x) :
    (derivedAug U (F.single 0)).H n (hf.equiv n x) = (compare U F).H n x :=
  (AddEquiv.ofBijective _ (qiso_derivedAug U (F.single 0) hf.cover n)).apply_symm_apply
    ((compare U F).H n x)


lemma equiv_nat (u : F.Arrow G) (h : Over U V u.base) {n : ℤ} (x) :
    u.H n (hf.equiv n x) = hg.equiv n ((map u h).H n x) := by
  apply (qiso_derivedAug V (G.single 0) hg.cover n).injective
  have e := Cx.Hom.congr_H (derivedAug_nat (u.single 0) h).symm (hf.equiv n x)
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply, derivedAug_equiv] at e
  rw [derivedAug_equiv]
  refine e.trans ?_
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using
    Cx.Hom.congr_H (compare_nat u h) x

end Good

/-! ## Coordinates -/

variable (U F)

def coord (n : ℤ) (s : Finset ι) (hs : s.Nonempty) : (cech U F).E n →+ Sec U F s where
  toFun x := Cx.single.val (x.val ⟨op s, hs⟩ 0)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {U F} {n : ℤ}

lemma ext {x y : (cech U F).E n}
    (h : ∀ (s : Finset ι) (hs : s.Nonempty), (s.card : ℤ) - 1 = n →
      coord U F n s hs x = coord U F n s hs y) : x = y := by
  apply Cell.Cochain.ext
  rintro ⟨⟨s⟩,hs⟩ q
  by_cases he : q = 0
  · subst q
    by_cases hn : (s.card : ℤ) - 1 = n
    · exact Cx.single.ext (h s hs hn)
    rw [x.supp, y.supp] <;> simpa using hn
  · exact (Cx.single.subsingleton he).elim ..


lemma coord_map (u : F.Arrow G) (h : Over U V u.base)
    (s : Finset ι) (hs : s.Nonempty) (x : (cech U F).E n) :
    coord V G n s hs ((map u h).f n x) = secMap u h s (coord U F n s hs x) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma coord_surjective {s : Finset ι} (hs : s.Nonempty)
    (hn : (s.card : ℤ) - 1 = n) : Surjective (coord U F n s hs) := by
  rintro z
  refine ⟨⟨fun t q => if h : t.1.unop = s ∧ q = 0 then ?_ else 0, ?_⟩, ?_⟩
  · obtain ⟨rfl,rfl⟩ := h
    exact Cx.single.mk 0 z
  · intro t q hne
    rw [dite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact hne (by simpa using hn)
  · dsimp only [coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    erw [dite_eq_left ⟨rfl,rfl⟩]
    rfl

abbrev dim (ι : Type) : ℤ := (Nat.card ι : ℤ) - 1

variable (U F)

lemma high (hn : dim ι < n) : Subsingleton ((cech U F).E n) := by
  constructor
  intro x y
  refine ext fun s _ h => False.elim ?_
  have := s.card_le_univ
  rw [dim, Nat.card_eq_fintype_card] at hn
  omega



lemma cycle_dim (x : (cech U F).E (dim ι)) : (cech U F).Cycle x :=
  (high U F (show dim ι < dim ι + 1 by omega)).elim ..

section
variable [Nonempty ι]

/-- The top term identifies with sections over the full intersection. -/
def topCoord : (cech U F).E (dim ι) ≃+ Sec U F Finset.univ :=
  AddEquiv.ofBijective (coord U F (dim ι) Finset.univ Finset.univ_nonempty)
    ⟨fun _ _ e => ext fun s _ h => by
      simp only [dim, Nat.card_eq_fintype_card, sub_left_inj, Int.natCast_inj,
        Finset.card_eq_iff_eq_univ] at h
      subst s
      exact e,
     coord_surjective _ (by simp [dim])⟩

variable {U F}

namespace Good
variable (hf : Good U F) (hg : Good V G)

/-- Class map to top sheaf cohomology from sections on full intersection. -/
def residue : Sec U F Finset.univ →+ F.H (dim ι) where
  toFun s := hf.equiv _ ((cech U F).cl ((topCoord U F).symm s))
  map_zero' := by rw [map_zero, Cx.cl_zero, map_zero]
  map_add' _ _ := by rw [map_add, Cx.cl_add (cycle_dim ..) (cycle_dim ..), map_add]

lemma residue_topCoord (x) :
    hf.residue (topCoord U F x) = hf.equiv _ ((cech U F).cl x) := by
  simp [residue]

lemma residue_surjective : Surjective hf.residue := by
  intro y
  obtain ⟨y,rfl⟩ := (hf.equiv _).surjective y
  obtain ⟨x,_,rfl⟩ := (cech U F).cl_surj y
  exact ⟨_,hf.residue_topCoord x⟩


lemma residue_nat (u : F.Arrow G) (h : Over U V u.base) (s) :
    u.H (dim ι) (hf.residue s) = hg.residue (secMap u h Finset.univ s) := by
  obtain ⟨x,rfl⟩ := (topCoord U F).surjective s
  rw [residue_topCoord, equiv_nat hf hg u h, Cx.Hom.H_cl _ (cycle_dim ..),
    ← residue_topCoord]
  rfl

variable {R : Type*} [Ring R] [F.Scalar R]

lemma residue_smul (r : R) (s) :
    hf.residue (r • s) = r • hf.residue s := by
  rw [← F.smulMap_H, ← AbSh.Hom.arrow_H]
  exact (residue_nat hf hf (F.smulMap r).arrow (fun _ => le_rfl) s).symm

variable (R)

def residueLinear : Sec U F Finset.univ →ₗ[R] F.H (dim ι) :=
  ⟨hf.residue, fun r s => hf.residue_smul r s⟩

end Good
end

/-! ## Endomorphisms via a single open -/

def grow (i : ι) : Cube ι ⥤ Cube ι where
  obj s := op (insert i s.unop)
  map f := Cube.face (Finset.insert_subset_insert i (Cube.subset f))

abbrev diagGrow (i : ι) := (grow i).op ⋙ diag U F

def restrictGrowAux (P : (Cube ι)ᵒᵖ ⥤ Cx.{u}) (i : ι) :
    Cx.NatX P ((grow i).op ⋙ P) where
  app _ := P.map (Cube.face (Finset.subset_insert i _)).op
  naturality f := by
    dsimp only [Functor.comp_obj, Functor.comp_map]
    change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
    erw [← P.map_comp, ← P.map_comp]
    congr 1

def restrictGrow (i : ι) : Cx.NatX (diag U F) (diagGrow U F i) :=
  restrictGrowAux (diag U F) i

lemma vanish_grow (i : ι) (hn : n ≠ 0) :
    Subsingleton (((Cube.punctBase ι).coh (diagGrow U F i)).H n) := by
  have : Subsingleton (((diagGrow U F i).obj (op Cube.empty)).E n) :=
    Cx.single.subsingleton hn
  refine (qiso_aug (diagGrow U F i) (Cube.acyclic_axis _ i ?_) n).2.subsingleton
  intro a
  have : IsIso ((grow i).map ((Cube.hinge i).app a)) := by
    refine ⟨Cube.face ?_, Subsingleton.elim .., Subsingleton.elim ..⟩
    simp [grow, Cube.upper, Finset.cons_eq_insert]
  exact Cx.iso_qiso (asIso ((diag U F).map ((grow i).map ((Cube.hinge i).app a)).op))

/-- A family of maps out of localized sections. -/
structure Along (i : ι) where
  back (s : Finset ι) : Sec U F (insert i s) →+ Sec U F s
  compat {s t : Finset ι} (h : s ⊆ t) (z) :
    res U F h (back s z) =
      back t (res U F (Finset.insert_subset_insert i h) z)

namespace Along
variable {U F} {i : ι} (g : Along U F i)

def backNat : Cx.NatX (diagGrow U F i) (diag U F) where
  app s := Cx.single.map 0 (g.back s.unop.unop)
  naturality f := by
    ext n z : 2
    exact Cx.single.ext (g.compat (Cube.subset f.unop) _)

/-- The induced Čech endomorphism, factoring through localization. -/
def endo : cech U F ⟶ₖ cech U F :=
  ((Cube.punctBase ι).cohNat g.backNat).comp
    ((Cube.punctBase ι).cohNat (restrictGrow U F i))

lemma coord_endo (s : Finset ι) (hs : s.Nonempty) (x : (cech U F).E n) :
    coord U F n s hs (g.endo.f n x) =
      g.back s (res U F (Finset.subset_insert i s) (coord U F n s hs x)) := rfl

/-- Acts trivially in nonzero degree. -/
lemma endo_H (hn : n ≠ 0) (x) : g.endo.H n x = 0 := by
  rw [endo, Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact (congrArg _ ((vanish_grow U F i hn).elim _ 0)).trans (map_zero _)

end Along

end QC.Cech
end OAI.NumberTheory.Transcendence
