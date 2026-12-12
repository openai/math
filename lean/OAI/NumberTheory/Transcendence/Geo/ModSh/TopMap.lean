module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Maps of modules on spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

def TopSite.secLE (h : U ≤ Opens.comap f V) : ((map f).over V).Sec U :=
  Sheets.mkSec _ (fun _ hx ↦ ⟨h hx.down⟩) trivial

namespace RingSh.Map

variable (φ)

lemma regAt {s : S.Raw} (h : S.RegAt (f x) s) : R.RegAt x (φ.rawMap s) :=
  φ.good.regAt (h.pull f)

lemma regOn {s : S.Raw} {W : Set Y} (h : S.RegOn W s) :
    R.RegOn (f ⁻¹' W) (φ.rawMap s) :=
  fun _ hx ↦ φ.regAt (h hx)

/-- Restriction to any pair of opens. -/
def appLE (h : U ≤ Opens.comap f V) : S.Sec V →+* R.Sec U :=
  φ.sec (TopSite.secLE h)

def app (V : Opens Y) : S.Sec V →+* R.Sec (Opens.comap f V) :=
  φ.appLE le_rfl

@[simp] lemma appLE_apply (h : U ≤ Opens.comap f V) (s : S.Sec V) (x : X) (hx) :
    φ.appLE h s x hx = φ x (s (f x) ⟨h hx.down⟩) := rfl

@[simp] lemma app_apply (s : S.Sec V) (x : X) (hx) :
    φ.app V s x hx = φ x (s (f x) hx) := rfl

/-- Composition, strictly over the composite continuous map. -/
def topComp (ψ : Map (TopSite.map g) T S) : Map (TopSite.map (g.comp f)) T R where
  stalk x := (φ x).comp (ψ (f x))
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ φ.regAt (ψ.regAt h)

@[simp] lemma topComp_stalk (ψ : Map (TopSite.map g) T S) (x : X) :
    φ.topComp ψ x = (φ x).comp (ψ (f x)) := rfl

@[simp] lemma topComp_rawMap (ψ : Map (TopSite.map g) T S) :
    (φ.topComp ψ).rawMap = φ.rawMap.comp ψ.rawMap := rfl

def topId (R : RingSh (TopSite X)) : Map (TopSite.map (.id X)) R R where
  stalk x := RingHom.id (R x)
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk (x : X) : topId R x = RingHom.id (R x) := rfl

@[simp] lemma topId_rawMap : (topId R).rawMap = RingHom.id _ := rfl

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

lemma regAt {s : N.Raw} (h : N.RegAt (f x) s) : M.RegAt x (u.rawMap s) :=
  u.good.regAt (h.pull f)

lemma regOn {s : N.Raw} {W : Set Y} (h : N.RegOn W s) :
    M.RegOn (f ⁻¹' W) (u.rawMap s) :=
  fun _ hx ↦ u.regAt (h hx)

def appLE (h : U ≤ Opens.comap f V) : N.Sec V →ₛₗ[φ.appLE h] M.Sec U :=
  u.sec (TopSite.secLE h)

def app (V : Opens Y) : N.Sec V →ₛₗ[φ.app V] M.Sec (Opens.comap f V) :=
  u.appLE le_rfl

@[simp] lemma appLE_apply (h : U ≤ Opens.comap f V) (s : N.Sec V) (x : X) (hx) :
    u.appLE h s x hx = u x (s (f x) ⟨h hx.down⟩) := rfl

@[simp] lemma app_apply (s : N.Sec V) (x : X) (hx) :
    u.app V s x hx = u x (s (f x) hx) := rfl

variable {P : ModSh T} {ψ : RingSh.Map (TopSite.map g) T S}

def topComp (v : Map ψ P N) : Map (φ.topComp ψ) P M where
  stalk x := u.comp v x
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ u.regAt (v.regAt h)

@[simp] lemma topComp_stalk_apply (v : Map ψ P N) (x : X) (s : P (g (f x))) :
    u.topComp v x s = u x (v (f x) s) := rfl

@[simp] lemma topComp_rawMap_apply (v : Map ψ P N) (s : P.Raw) :
    (u.topComp v).rawMap s = u.rawMap (v.rawMap s) := rfl

def topId (M : ModSh R) : Map (RingSh.Map.topId R) M M where
  stalk x := id M x
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ h

@[simp] lemma topId_stalk_apply (x : X) (s : M x) : topId M x s = s := rfl

@[simp] lemma topId_rawMap_apply (s : M.Raw) : (topId M).rawMap s = s := rfl

end ModSh.Map

namespace ModSh

/-- As `HomRegOn`, for a relative map. -/
def MapRegOn (φ : RingSh.Map (TopSite.map f) S R)
    (N : ModSh S) (M : ModSh R) (W : Set X)
    (u : ∀ x, N (f x) →ₛₗ[φ x] M x) : Prop :=
  ∀ ⦃x⦄, x ∈ W → ∀ ⦃s⦄, N.RegAt (f x) s → M.RegAt x (fun y ↦ u y (s (f y)))

lemma Map.mapRegOn (u : Map φ N M) (W : Set X) : MapRegOn φ N M W u :=
  fun _ _ _ h ↦ u.regAt h

namespace MapRegOn

variable {u : ∀ x, N (f x) →ₛₗ[φ x] M x}

lemma mono (h : MapRegOn φ N M W u) {W' : Set X} (hW : W' ⊆ W) :
    MapRegOn φ N M W' u :=
  fun _ hx _ hs ↦ h (hW hx) hs

lemma regAt_pull (h : MapRegOn φ N M W u) (hx : x ∈ W) {s : ∀ x, N (f x)}
    (hs : ((TopSite.map f).pullMod N).RegAt x s) :
    M.RegAt x (fun y ↦ u y (s y)) := by
  obtain ⟨t, ht, e⟩ := Sheets.regAt_pull_iff.mp hs
  exact (h hx ht).congr (e.mono fun y ↦ congrArg (u y))

lemma good (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V)
    {s : N.Fam V} (hs : N.Good s) :
    M.Good (fun y hy ↦ u y (s (f y) ⟨e hy.down⟩) : M.Fam U) :=
  Sheets.good_of_regAt (a := ((TopSite.map f).pullMod N).sheets)
    (f := fun x ↦ u x) (fun _ hx _ ↦ h.regAt_pull hx)
    ((hs.pull f).res (CategoryTheory.homOfLE e))

def appLE (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V) :
    N.Sec V →ₛₗ[φ.appLE e] M.Sec U where
  toFun s := M.sheets.mkSec _ (h.good e s.good)
  map_add' _ _ := by ext; exact map_add (u _) _ _
  map_smul' _ _ := by ext; exact LinearMap.map_smulₛₗ (u _) _ _

@[simp] lemma appLE_apply (h : MapRegOn φ N M U u) (e : U ≤ Opens.comap f V)
    (s : N.Sec V) (x : X) (hx) :
    h.appLE e s x hx = u x (s (f x) ⟨e hx.down⟩) := rfl

end MapRegOn
end ModSh

namespace RingSh

abbrev onSet (R : RingSh (TopSite X)) (W : Set X) : RingSh (TopSite W) :=
  (TopSite.subtype W).pullRing R

def secEquivOnSet (R : RingSh (TopSite X)) (U : Opens X) :
    R.Sec U ≃+* (R.onSet U).Sections where
  toEquiv := R.sheets.secEquivOnSet U
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma secEquivOnSet_apply (s : R.Sec U) (x : U) :
    R.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] lemma secEquivOnSet_symm_apply (s : (R.onSet U).Sections) (x hx) :
    (R.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

end RingSh

namespace ModSh

abbrev onSet (M : ModSh R) (W : Set X) : ModSh (R.onSet W) :=
  (TopSite.subtype W).pullMod M

def secEquivOnSet (M : ModSh R) (U : Opens X) :
    M.Sec U ≃+ (M.onSet U).Sections where
  __ := M.sheets.secEquivOnSet U
  map_add' _ _ := rfl

lemma secEquivOnSet_smul (r : R.Sec U) (s : M.Sec U) :
    M.secEquivOnSet U (r • s) = R.secEquivOnSet U r • M.secEquivOnSet U s := rfl

@[simp] lemma secEquivOnSet_apply (s : M.Sec U) (x : U) :
    M.secEquivOnSet U s x () = s x ⟨x.property⟩ := rfl

@[simp] lemma secEquivOnSet_symm_apply (s : (M.onSet U).Sections) (x hx) :
    (M.secEquivOnSet U).symm s x hx = s ⟨x, hx.down⟩ () := rfl

variable {P : ModSh R}

def HomRegOn.onSet {u : ∀ x, M x →ₗ[R x] P x} (h : M.HomRegOn P W u) :
    (M.onSet W).Hom (P.onSet W) where
  stalk x := u x
  good := Sheets.map_pull_iff.mpr fun x s hs ↦
    Sheets.RegAt.pull (b := P.sheets) (x := x) (TopSite.val W)
      (s := fun y ↦ u y (s y)) (h x.property hs)

@[simp] lemma HomRegOn.onSet_stalk {u : ∀ x, M x →ₗ[R x] P x}
    (h : M.HomRegOn P W u) (x : W) (v : M x) :
    h.onSet x v = u x v := rfl

lemma homRegOn_iff_map {u : ∀ x, M x →ₗ[R x] P x} (ho : IsOpen W) :
    M.HomRegOn P W u ↔
      (M.onSet W).sheets.Map (P.onSet W).sheets (fun x ↦ u x) := by
  refine ⟨fun h ↦ h.onSet.good, ?_⟩
  intro h x hx s hs
  apply Sheets.regAt_of_pull (TopSite.val W) ⟨x,hx⟩
    (ho.isOpenMap_subtype_val.nhds_le _)
  let w : W := ⟨x, hx⟩
  have hs' : M.sheets.RegAt ((TopSite.val W) w) s := hs
  have hp := Sheets.RegAt.pull (TopSite.val W) (x := w) hs'
  exact h.regAt hp

lemma Hom.exists_extend (v : (M.onSet W).Hom (P.onSet W)) (ho : IsOpen W) :
    ∃ u : ∀ x, M x →ₗ[R x] P x, M.HomRegOn P W u ∧
      ∀ (x : W) t, u x t = v x t := by
  classical
  let u (x : X) : M x →ₗ[R x] P x :=
    if h : x ∈ W then v ⟨x,h⟩ else 0
  have e : ∀ (x : W) t, u x t = v x t := by
    rintro ⟨x,h⟩ t
    simp only [u, dite_eq_left h]
  exact ⟨u, (homRegOn_iff_map ho).mpr fun _ _ hs ↦
    (v.good hs).congr (fun _ _ ↦ (e _ _).symm), e⟩

end ModSh

end OAI.NumberTheory.Transcendence
