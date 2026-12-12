module

public import OAI.NumberTheory.Transcendence.TopSite.Coverage
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Total
public import OAI.NumberTheory.Transcendence.ModSh.Comparison
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits TopologicalSpace Opposite
open scoped ToposInterop RingSh.Realization

variable {X : TopCat.{0}}

namespace Sheets

variable {C : Type*} [Category.{0} C] {CC : C → Type} {FC : C → C → Type*}
  [∀ M N, FunLike (FC M N) (CC M) (CC N)] [ConcreteCategory C FC]

/-- Identification with a Mathlib (pre)sheaf on sections. -/
structure TopRealization {A : X → Type*} (a : TopSheets A) (F : X.Presheaf C) where
  app (U : Opens X) : ToType (F.obj (op U)) ≃ a.Sec U
  naturality {U V : Opens X} (i : V ⟶ U) s :
    app V (F.map i.op s) = (app U s).res i

namespace TopRealization

variable {A : X → Type*} {a : TopSheets A} {F : X.Presheaf C}
variable (e : TopRealization a F)

lemma naturality_symm {U V : Opens X} (i : V ⟶ U) (s : a.Sec U) :
    (e.app V).symm (s.res i) = F.map i.op ((e.app U).symm s) := by
  apply (e.app V).injective
  rw [Equiv.apply_symm_apply, naturality, Equiv.apply_symm_apply]

variable [HasColimits.{0} C]

def toStalk (x : X) : A x → ToType (F.stalk x) :=
  secLift (a := a) (fun U hx s => F.germ U x hx.down ((e.app U).symm s))
    (fun _ _ i hx s => by rw [naturality_symm, F.germ_res_apply])

lemma toStalk_eval (U : Opens X) (x : X) (hx) (s : a.Sec U) :
    e.toStalk x (s x hx) = F.germ U x hx.down ((e.app U).symm s) :=
  secLift_app _ _ hx s

variable [PreservesFilteredColimits (forget C)]

lemma bijective_toStalk (x : X) : Function.Bijective (e.toStalk x) := by
  constructor
  · intro y z eq
    obtain ⟨U, hx, s, t, rfl, rfl⟩ := a.exists_sec₂ a y z
    rw [e.toStalk_eval U, e.toStalk_eval U] at eq
    obtain ⟨V, hx', i, j, eq'⟩ := F.germ_eq _ _ _ _ _ eq
    rw [← naturality_symm, ← naturality_symm] at eq'
    exact congrArg (fun s : a.Sec V => s x ⟨hx'⟩) ((e.app V).symm.injective eq')
  · intro y
    obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq y
    exact ⟨e.app U s x ⟨hx⟩, by rw [e.toStalk_eval, Equiv.symm_apply_apply]⟩

def stalk (x : X) : ToType (F.stalk x) ≃ A x :=
  (Equiv.ofBijective _ (e.bijective_toStalk x)).symm

lemma stalk_germ (U : Opens X) (x : X) (hx : x ∈ U) s :
    e.stalk x (F.germ U x hx s) = e.app U s x ⟨hx⟩ := by
  apply (e.stalk x).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = e.toStalk _ _
  rw [e.toStalk_eval, Equiv.symm_apply_apply]

/-- Comparison of total spaces over the base. -/
def etaleHomeo : F.EtaleSpace ≃ₜ a.Total where
  toFun g := ⟨g.base, e.stalk _ g.germ⟩
  invFun z := ⟨z.base, (e.stalk _).symm z.fiber⟩
  left_inv _ := congrArg _ ((e.stalk _).symm_apply_apply _)
  right_inv _ := congrArg _ ((e.stalk _).apply_symm_apply _)
  continuous_toFun := by
    rw [continuous_def]
    intro W hW
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    obtain ⟨U, hx, s, hs⟩ := F.exists_germ_eq g.germ
    have compat (g' : F.EtaleSpace) hx' (hs' : F.germ U g'.base hx' s = g'.germ) :
        (⟨g'.base, e.stalk _ g'.germ⟩ : a.Total) = a.graph (e.app U s) ⟨g'.base, hx'⟩ :=
      congrArg (Total.mk g'.base) (by rw [← hs', stalk_germ])
    have hopen := U.isOpen.isOpenMap_subtype_val _
      (Total.isOpen_iff.mp hW U (e.app U s))
    have hb := TopCat.Presheaf.EtaleSpace.continuous_base F
    filter_upwards [g.eventually_nhds hx s hs,
      (hopen.preimage hb).mem_nhds (x := g) ⟨⟨g.base, hx⟩, by
        rw [Set.mem_preimage, ← compat g hx hs]; exact hg, rfl⟩]
    rintro g' ⟨hx', hs'⟩ ⟨y, hy, e'⟩
    obtain rfl : y = ⟨g'.base, hx'⟩ := Subtype.ext e'
    change (⟨g'.base, _⟩ : a.Total) ∈ W
    rw [compat g' hx' hs'.symm]
    exact hy
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨U, s, rfl⟩
    refine Eq.mp (congrArg IsOpen ?_) (e.app U s).good.isOpen_range_graph
    ext z
    change _ ↔ ∃ hx, (e.stalk z.base).symm z.fiber = F.germ U z.base hx s
    rw [mem_range_graph]
    simp_rw [Equiv.symm_apply_eq, stalk_germ]
    exact ⟨fun ⟨h, r⟩ => ⟨h.down, r.symm⟩, fun ⟨h, r⟩ => ⟨⟨h⟩, r.symm⟩⟩

lemma etaleHomeo_base (g : F.EtaleSpace) : (e.etaleHomeo g).base = g.base := rfl

lemma exists_germ₂ {D : Type*} [Category.{0} D] {CD : D → Type} {FD : D → D → Type*}
    [∀ M N, FunLike (FD M N) (CD M) (CD N)] [ConcreteCategory D FD]
    [HasColimits.{0} D] [PreservesFilteredColimits (forget D)]
    (F : X.Presheaf C) (G : X.Presheaf D) {x : X} (s : ToType (F.stalk x))
    (t : ToType (G.stalk x)) :
    ∃ (U : Opens X) (hx : x ∈ U) (u : ToType (F.obj (op U))) (v : ToType (G.obj (op U))),
      F.germ U x hx u = s ∧ G.germ U x hx v = t := by
  obtain ⟨U, hx, u, rfl⟩ := F.exists_germ_eq s
  obtain ⟨V, i, hx', v, rfl⟩ := G.exists_le_germ_eq t hx
  exact ⟨V, hx', _, v, F.germ_res_apply (homOfLE i) x hx' u, rfl⟩

lemma stalk_map {B : X → Type*} {b : TopSheets B} {G : X.Presheaf C}
    (d : TopRealization b G) (f : F ⟶ G) (x : X) (g : A x → B x)
    (h : ∀ U hx s, d.app U (f.app (op U) s) x hx = g (e.app U s x hx))
    (s : ToType (F.stalk x)) :
    d.stalk x ((TopCat.Presheaf.stalkFunctor C x).map f s) = g (e.stalk x s) := by
  obtain ⟨U, hx, s, rfl⟩ := F.exists_germ_eq s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, stalk_germ, stalk_germ, h]

end TopRealization

end Sheets

namespace Sh

variable (A : Sh.{0, 0} (TopSite X))

abbrev topPresheaf : X.Presheaf Type := A.presheaf

def topRealization : A.sheets.TopRealization A.topPresheaf where
  app U := _root_.Equiv.refl (A.sheets.Sec U)
  naturality _ _ := rfl

/-- Comparison with topological stalks of the presheaf of sections. -/
def topStalk (x : X) : A.topPresheaf.stalk x ≃ A x := A.topRealization.stalk x

lemma topStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) (s : A.sheets.Sec U) :
    A.topStalk x (A.topPresheaf.germ U x hx s) = s x ⟨hx⟩ :=
  A.topRealization.stalk_germ U x hx s

variable {A} {B : Sh.{0, 0} (TopSite X)}

lemma topStalk_map (f : A.Hom B) (x : X) (s : A.topPresheaf.stalk x) :
    B.topStalk x ((TopCat.Presheaf.stalkFunctor _ x).map
      (onPresheaf f) s) = f.app x (A.topStalk x s) :=
  A.topRealization.stalk_map B.topRealization (onPresheaf f)
    x (f.app x) (fun _ _ _ => rfl) s

end Sh

namespace AbSh

variable (A : AbSh.{0, 0} (TopSite X))

abbrev topPresheaf : X.Presheaf AddCommGrpCat.{0} := A.presheaf

def topRealization : A.sheets.TopRealization A.topPresheaf where
  app U := _root_.Equiv.refl (A.sheets.Sec U)
  naturality _ _ := rfl

/-- Comparison with topological stalks of the presheaf of sections. -/
def topStalk (x : X) : A.topPresheaf.stalk x ≃+ A.stalk x where
  toEquiv := A.topRealization.stalk x
  map_add' s t := by
    obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ s t
    simp only [_root_.Equiv.toFun_as_coe]
    rw [← map_add, A.topRealization.stalk_germ, A.topRealization.stalk_germ,
        A.topRealization.stalk_germ]
    rfl

lemma topStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) (s : A.sheets.Sec U) :
    A.topStalk x (A.topPresheaf.germ U x hx s) = s x ⟨hx⟩ :=
  A.topRealization.stalk_germ U x hx s

variable {A} {B : AbSh.{0, 0} (TopSite X)}

lemma topStalk_map (f : A.Hom B) (x : X) (s : A.topPresheaf.stalk x) :
    B.topStalk x ((TopCat.Presheaf.stalkFunctor _ x).map
      (f.onPresheaf) s) = f.app x (A.topStalk x s) :=
  A.topRealization.stalk_map B.topRealization (f.onPresheaf)
    x (f.app x) (fun _ _ _ => rfl) s

end AbSh

namespace RingSh

variable (A : RingSh.{0, 0} (TopSite X))

abbrev topPresheaf : X.Presheaf CommRingCat.{0} := A.presheaf

def topRealization : A.sheets.TopRealization A.topPresheaf where
  app U := _root_.Equiv.refl (A.sheets.Sec U)
  naturality _ _ := rfl

/-- Comparison with topological stalks of the presheaf of sections. -/
def topStalk (x : X) : A.topPresheaf.stalk x ≃+* A.stalk x where
  toEquiv := A.topRealization.stalk x
  map_add' s t := by
    obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ s t
    simp only [_root_.Equiv.toFun_as_coe]
    rw [← map_add, A.topRealization.stalk_germ, A.topRealization.stalk_germ,
        A.topRealization.stalk_germ]
    rfl
  map_mul' s t := by
    obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ s t
    simp only [_root_.Equiv.toFun_as_coe]
    rw [← map_mul, A.topRealization.stalk_germ, A.topRealization.stalk_germ,
        A.topRealization.stalk_germ]
    rfl

lemma topStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) (s : A.sheets.Sec U) :
    A.topStalk x (A.topPresheaf.germ U x hx s) = s x ⟨hx⟩ :=
  A.topRealization.stalk_germ U x hx s

variable {A} {B : RingSh.{0, 0} (TopSite X)}

lemma topStalk_map (f : A.Hom B) (x : X) (s : A.topPresheaf.stalk x) :
    B.topStalk x ((TopCat.Presheaf.stalkFunctor _ x).map
      (((ringFunctor (TopSite.topology_eq X)).map f).hom) s) = f x (A.topStalk x s) :=
  A.topRealization.stalk_map B.topRealization (((ringFunctor (TopSite.topology_eq X)).map f).hom)
    x (f x) (fun _ _ _ => rfl) s

end RingSh

namespace RingSh.Realization

variable {R : RingSh.{0, 0} (TopSite X)} {R' : X.Sheaf RingCat.{0}}
variable (e : Realization R R')

def topRealization : R.sheets.TopRealization R'.presheaf where
  app U := (e.app U).toEquiv
  naturality := e.naturality

/-- Comparison for the ring-valued sheaf under an identification. -/
def topStalk (x : X) : R'.presheaf.stalk x ≃+* R x where
  toEquiv := e.topRealization.stalk x
  map_add' s t := by
    obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ s t
    simp only [_root_.Equiv.toFun_as_coe]
    rw [← map_add, e.topRealization.stalk_germ, e.topRealization.stalk_germ,
      e.topRealization.stalk_germ]
    exact congrArg (fun s : R.Sec U => s x ⟨hx⟩) (map_add (e.app U) u v)
  map_mul' s t := by
    obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ s t
    simp only [_root_.Equiv.toFun_as_coe]
    rw [← map_mul, e.topRealization.stalk_germ, e.topRealization.stalk_germ,
      e.topRealization.stalk_germ]
    exact congrArg (fun s : R.Sec U => s x ⟨hx⟩) (map_mul (e.app U) u v)

lemma topStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) s :
    e.topStalk x (R'.presheaf.germ U x hx s) = e.app U s x ⟨hx⟩ :=
  e.topRealization.stalk_germ U x hx s

variable (M : ModSh.{0, 0, 0} R)

abbrev topModPresheaf : PresheafOfModules R'.presheaf := (e.modObj M).val

abbrev topModAb : X.Presheaf AddCommGrpCat.{0} := (e.topModPresheaf M).presheaf

/-- Comparison for modules, on underlying abelian groups. -/
def topModStalk (x : X) : (e.topModAb M).stalk x ≃+ M x :=
  M.toAbSh.topStalk x

lemma topModStalk_germ (U : Opens X) (x : X) (hx : x ∈ U) s :
    e.topModStalk M x ((e.topModAb M).germ U x hx s) = e.modSec M U s x ⟨hx⟩ :=
  M.toAbSh.topStalk_germ U x hx s

lemma topModStalk_smul (x : X) (r : R'.presheaf.stalk x) (s : (e.topModAb M).stalk x) :
    e.topModStalk M x (r • s) = e.topStalk x r • e.topModStalk M x s := by
  obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ r s
  erw [← (e.topModPresheaf M).germ_ringCat_smul x U hx u v, topStalk_germ,
    topModStalk_germ, topModStalk_germ]
  rfl

section CommRing

variable {R' : X.Sheaf CommRingCat.{0}}
  (e : Realization R ((sheafCompose _ (forget₂ _ RingCat)).obj R'))
  (M : ModSh.{0, 0, 0} R)

abbrev topModCommRing :
    PresheafOfModules (R'.presheaf ⋙ forget₂ _ RingCat) := e.topModPresheaf M

abbrev topModCommAb : X.Presheaf AddCommGrpCat.{0} := (e.topModCommRing M).presheaf

lemma topModStalk_smul_comm (x : X) (ρ : R'.presheaf.stalk x → R x)
    (h : ∀ U hx u, ρ (R'.presheaf.germ U x hx u) = e.app U u x ⟨hx⟩)
    (r : R'.presheaf.stalk x) (s : (e.topModCommAb M).stalk x) :
    e.topModStalk M x (show (e.topModCommAb M).stalk x from r • s) =
    ρ r • e.topModStalk M x s := by
  obtain ⟨U, hx, u, v, rfl, rfl⟩ := Sheets.TopRealization.exists_germ₂ _ _ r s
  rw [← (e.topModCommRing M).germ_smul x U hx u v, h]
  erw [e.topModStalk_germ M U x hx, e.topModStalk_germ M U x hx]
  rfl

end CommRing

end RingSh.Realization

end OAI.NumberTheory.Transcendence
