module

public import OAI.NumberTheory.Transcendence.Geo.QC.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pi

/-!
# Cohomology for sheaves of modules

Wrappers around the `AbSh` cohomology API; `M.H i` is `M.ab.H i`.
Use `letI := M.scalar α`, where `α : A →+* R.Sections`, to get a module
structure over `A` (also on `M.HOn U i`).

Maps on cohomology are additive homs by default; see also `HLinear`,
`HOnLinear`. For long exact sequences see `ShortExact`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace ModSh

variable {S T Z : Site}
variable {R : RingSh S} {P : RingSh T} {Q : RingSh Z}
variable {f : Geom T S} {g : Geom Z T}
variable {φ : RingSh.Map f R P} {ψ : RingSh.Map g P Q}
variable {A B : Type*} [CommRing A] [CommRing B] {σ : A →+* B}
variable {U : Sh S} {U' : Sh S} {U'' : Sh S}
variable {V : Sh T} {V' : Sh T} {W : Sh Z}

section
variable (M : ModSh R)

/-- Module cohomology (over any sheet). -/
abbrev HOn := M.ab.HOn

/-- Module cohomology. -/
abbrev H := M.ab.H

lemma HOn_neg (U : Sh S) {i : ℤ} (h : i < 0) : Subsingleton (M.HOn U i) :=
  M.ab.HOn_neg U h

lemma H_neg {i : ℤ} (h : i < 0) : Subsingleton (M.H i) := M.ab.H_neg h

abbrev AcyclicOn := M.ab.AcyclicOn
abbrev Acyclic := M.ab.Acyclic

def resH (k : U'.Hom U) (i : ℤ) : M.HOn U i →+ M.HOn U' i := M.ab.resH k i

@[simp] lemma resH_id (U : Sh S) (i : ℤ) : M.resH U.sheets.id i = .id _ :=
  AbSh.resH_id i

lemma resH_comp (k : U'.Hom U) (l : U''.Hom U') (i : ℤ) :
    M.resH (k.comp l) i = (M.resH l i).comp (M.resH k i) :=
  M.ab.resH_comp k l i

lemma resH_smul (α : A →+* R.Sections) (k : U'.Hom U) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    M.resH k i (a • x) = a • M.resH k i x :=
  letI := M.scalar α
  AbSh.resH_smul k i a x

/-- Use `hZeroOnSec` for cohomology over an object. -/
def hZeroOn (U : Sh S) : M.Over U.sheets ≃+ M.HOn U 0 := M.ab.hZeroOn U

def hZeroOnSec (U : S.Obj) : M.Sec U ≃+ M.HOn (S.yon U) 0 := M.hZeroOn (S.yon U)

def hZero : M.Sections ≃+ M.H 0 := M.ab.hZero

lemma resH_hZeroOn (k : U'.Hom U) (s) :
    M.resH k 0 (M.hZeroOn U s) = M.hZeroOn U' (M.pre k s) :=
  M.ab.resH_hZeroOn k s

variable (α : A →+* R.Sections)

lemma hZeroOn_smul (U : Sh S) (a : A) (s) :
    letI := M.scalar α
    M.hZeroOn U (R.toOver U.sheets (α a) • s) = a • M.hZeroOn U s :=
  letI := M.scalar α
  M.ab.hZeroOn_smul U a s

lemma hZeroOnSec_smul (U : S.Obj) (a : A) (s) :
    letI := M.scalar α
    M.hZeroOnSec U (R.toSec U (α a) • s) = a • M.hZeroOnSec U s :=
  M.hZeroOn_smul α (S.yon U) a s

lemma hZero_smul (a : A) (s) :
    letI := M.scalar α
    M.hZero (α a • s) = a • M.hZero s :=
  letI := M.scalar α
  M.ab.hZero_smul a s

def hZeroLinear :
    letI := Module.compHom M.Sections α
    letI := M.scalar α
    M.Sections ≃ₗ[A] M.H 0 :=
  letI := Module.compHom M.Sections α
  letI := M.scalar α
  { M.hZero with map_smul' := M.hZero_smul α }

lemma hZeroLinear_apply (s) :
    letI := Module.compHom M.Sections α
    letI := M.scalar α
    M.hZeroLinear α s = M.hZero s := rfl

end

variable {M : ModSh R} {M' : ModSh R} {M'' : ModSh R}
variable {N : ModSh P} {N' : ModSh P} {L : ModSh Q}

namespace Hom

def HOn (u : M.Hom M') (U : Sh S) (i : ℤ) : M.HOn U i →+ M'.HOn U i :=
  u.ab.HOn U i

def H (u : M.Hom M') (i : ℤ) : M.H i →+ M'.H i :=
  u.ab.H i

lemma HOn_hZeroOn (u : M.Hom M') (U : Sh S) (s) :
    u.HOn U 0 (M.hZeroOn U s) = M'.hZeroOn U (u.over _ s) :=
  u.ab.HOn_hZeroOn U s

lemma HOn_hZeroOnSec (u : M.Hom M') (U : S.Obj) (s) :
    u.HOn _ 0 (M.hZeroOnSec U s) = M'.hZeroOnSec U (u.sec U s) :=
  u.HOn_hZeroOn (S.yon U) s

lemma H_hZero (u : M.Hom M') (s) :
    u.H 0 (M.hZero s) = M'.hZero (u.sections s) :=
  u.ab.H_hZero s

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn U i = .id _ :=
  AbSh.Hom.id_HOn U i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Hom.id_H i

lemma comp_HOn (v : M'.Hom M'') (u : M.Hom M') (U : Sh S) (i : ℤ) :
    (v.comp u).HOn U i = (v.HOn U i).comp (u.HOn U i) :=
  v.ab.comp_HOn u.ab U i

lemma comp_H (v : M'.Hom M'') (u : M.Hom M') (i : ℤ) :
    (v.comp u).H i = (v.H i).comp (u.H i) :=
  v.ab.comp_H u.ab i

lemma HOn_res (u : M.Hom M') (k : U'.Hom U) (i : ℤ) :
    (u.HOn U' i).comp (M.resH k i) = (M'.resH k i).comp (u.HOn U i) :=
  u.ab.HOn_res k i

@[simp] lemma zero_HOn (U : Sh S) (i : ℤ) : (0 : M.Hom M').HOn U i = 0 :=
  AbSh.Hom.zero_HOn U i

@[simp] lemma zero_H (i : ℤ) : (0 : M.Hom M').H i = 0 := AbSh.Hom.zero_H i

lemma add_HOn (u v : M.Hom M') (U : Sh S) (i : ℤ) :
    (u + v).HOn U i = u.HOn U i + v.HOn U i :=
  u.ab.add_HOn v.ab U i

lemma add_H (u v : M.Hom M') (i : ℤ) : (u + v).H i = u.H i + v.H i :=
  u.ab.add_H v.ab i

def HOnAdd (U : Sh S) (i : ℤ) : M.Hom M' →+ (M.HOn U i →+ M'.HOn U i) where
  toFun u := u.HOn U i
  map_zero' := zero_HOn U i
  map_add' u v := add_HOn u v U i

def HAdd (i : ℤ) : M.Hom M' →+ (M.H i →+ M'.H i) where
  toFun u := u.H i
  map_zero' := zero_H i
  map_add' u v := add_H u v i

lemma sum_HOn {ι : Type*} (s : Finset ι) (u : ι → M.Hom M') (U : Sh S) (i : ℤ) :
    (∑ j ∈ s, u j).HOn U i = ∑ j ∈ s, (u j).HOn U i :=
  map_sum (HOnAdd U i) u s

lemma sum_H {ι : Type*} (s : Finset ι) (u : ι → M.Hom M') (i : ℤ) :
    (∑ j ∈ s, u j).H i = ∑ j ∈ s, (u j).H i :=
  map_sum (HAdd i) u s

variable (u : M.Hom M') (α : A →+* R.Sections)

lemma HOn_smul (U : Sh S) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HOn U i (a • x) = a • u.HOn U i x :=
  letI := M.scalar α
  letI := M'.scalar α
  (u.linear_ab α).HOn_smul U i a x

def HOnLinear (U : Sh S) (i : ℤ) :
    letI := M.scalar α
    letI := M'.scalar α
    M.HOn U i →ₗ[A] M'.HOn U i :=
  letI := M.scalar α
  letI := M'.scalar α
  ⟨u.HOn U i, u.HOn_smul α U i⟩

lemma HOnLinear_apply (U : Sh S) (i : ℤ) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HOnLinear α U i x = u.HOn U i x := rfl

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.H i (a • x) = a • u.H i x :=
  letI := M.scalar α
  letI := M'.scalar α
  (u.linear_ab α).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := M'.scalar α
    M.H i →ₗ[A] M'.H i :=
  letI := M.scalar α
  letI := M'.scalar α
  ⟨u.H i, u.H_smul α i⟩

lemma HLinear_apply (i : ℤ) (x) :
    letI := M.scalar α
    letI := M'.scalar α
    u.HLinear α i x = u.H i x := rfl

end Hom

/-- Multiply a sheaf by a global section. -/
def smulEnd (M : ModSh R) (a : R.Sections) : M.Hom M where
  stalk p := a p () • LinearMap.id
  good _ _ hx := M.good_smul (a.isGlobal _) hx

lemma smulEnd_apply (a : R.Sections) (p : S.pt) (x : M p) :
    M.smulEnd a p x = a p () • x := rfl

lemma smulEnd_HOn (α : A →+* R.Sections) (a : A) (U : Sh S) (i : ℤ) (x) :
    letI := M.scalar α
    (M.smulEnd (α a)).HOn U i x = a • x :=
  letI := M.scalar α
  M.ab.smulMap_HOn a U i x

lemma smulEnd_H (α : A →+* R.Sections) (a : A) (i : ℤ) (x) :
    letI := M.scalar α
    (M.smulEnd (α a)).H i x = a • x :=
  letI := M.scalar α
  M.ab.smulMap_H a i x

namespace Map

@[implicit_reducible] def arrow (u : Map φ M N) : M.ab.Arrow N.ab :=
  .ofHom f u.ab

lemma arrow_app (u : Map φ M N) (p : T.pt) (x : M (f p)) :
    u.arrow.app p x = u p x := rfl

def HOn (u : Map φ M N) (k : Sh.Piece f U V) (i : ℤ) :
    M.HOn U i →+ N.HOn V i := u.arrow.HOn k i

def H (u : Map φ M N) (i : ℤ) : M.H i →+ N.H i := u.arrow.H i

lemma HOn_hZeroOn (u : Map φ M N) (k : Sh.Piece f U V) (s) :
    u.HOn k 0 (M.hZeroOn U s) = N.hZeroOn V (u.over k.hom s) :=
  u.arrow.HOn_hZeroOn k s

lemma H_hZero (u : Map φ M N) (s) :
    u.H 0 (M.hZero s) = N.hZero (u.sections s) :=
  u.arrow.H_hZero s

lemma ofId_HOn (u : M.Hom M') (U : Sh S) (i : ℤ) :
    (ofId u).HOn (.id U) i = u.HOn U i :=
  u.ab.arrow_HOn U i

lemma ofId_H (u : M.Hom M') (i : ℤ) : (ofId u).H i = u.H i := u.ab.arrow_H i

@[simp] lemma id_HOn (U : Sh S) (i : ℤ) : (id M).HOn (.id U) i = .id _ :=
  AbSh.Arrow.id_HOn i

@[simp] lemma id_H (i : ℤ) : (id M).H i = .id _ := AbSh.Arrow.id_H i

lemma id_HOn_ofHom (k : U'.Hom U) (i : ℤ) :
    (id M).HOn (.ofHom k) i = M.resH k i :=
  AbSh.Arrow.id_HOn_ofHom k i

lemma comp_HOn (v : Map ψ N L) (u : Map φ M N)
    (k : Sh.Piece f U V) (l : Sh.Piece g V W) (i : ℤ) :
    (v.comp u).HOn (k.trans l) i = (v.HOn l i).comp (u.HOn k i) :=
  v.arrow.comp_HOn u.arrow k l i

lemma comp_H (v : Map ψ N L) (u : Map φ M N) (i : ℤ) :
    (v.comp u).H i = (v.H i).comp (u.H i) :=
  v.arrow.comp_H u.arrow i

section
variable {f' : Geom T S} {φ' : RingSh.Map f' R P}
variable (u : Map φ M N) (u' : Map φ' M N) (e : f = f')
variable (h : ∀ s, u.rawMap s = u'.rawMap s)
include e h

lemma arrow_congr : u.arrow = u'.arrow := by
  subst f'
  exact AbSh.Arrow.ext_apply rfl <| fun p _ x =>
    u.stalk'_eq_of_rawMap u' h p _ rfl rfl x

lemma HOn_congr {k : Sh.Piece f U V} {k' : Sh.Piece f' U V}
    (hk : ∀ p (e : f p = f' p) x, e ▸ k.app p x = k'.app p x)
    (i : ℤ) : u.HOn k i = u'.HOn k' i :=
  AbSh.Arrow.HOn_congr (u.arrow_congr u' e h) hk i

lemma H_congr (i : ℤ) : u.H i = u'.H i :=
  congrArg (fun v => v.H i) (u.arrow_congr u' e h)

end

lemma precomp_HOn (u : Map φ M N) (v : M'.Hom M) (k : Sh.Piece f U V) (i : ℤ) :
    (u.precomp v).HOn k i = (u.HOn k i).comp (v.HOn U i) := by
  rw [← ofId_HOn, ← comp_HOn]
  exact HOn_congr _ _ (Geom.id_comp _).symm (fun _ => rfl) (fun _ _ _ => rfl) _

lemma precomp_H (u : Map φ M N) (v : M'.Hom M) (i : ℤ) :
    (u.precomp v).H i = (u.H i).comp (v.H i) :=
  u.precomp_HOn v (.unit f _) i

lemma postcomp_HOn (u : Map φ M N) (v : N.Hom N') (k : Sh.Piece f U V) (i : ℤ) :
    (u.postcomp v).HOn k i = (v.HOn V i).comp (u.HOn k i) := by
  rw [← ofId_HOn, ← comp_HOn]
  exact HOn_congr _ _ (Geom.comp_id _).symm (fun _ => rfl) (fun _ _ _ => rfl) _

lemma postcomp_H (u : Map φ M N) (v : N.Hom N') (i : ℤ) :
    (u.postcomp v).H i = (v.H i).comp (u.H i) :=
  u.postcomp_HOn v (.unit f _) i

lemma HOn_pre (u : Map φ M N) (k : Sh.Piece f U V) (l : V'.Hom V) (i : ℤ) :
    u.HOn (k.pre l) i = (N.resH l i).comp (u.HOn k i) :=
  u.arrow.HOn_pre k l i

lemma HOn_post (u : Map φ M N) (k : Sh.Piece f U V) (l : U.Hom U') (i : ℤ) :
    u.HOn (k.post l) i = (u.HOn k i).comp (M.resH l i) :=
  u.arrow.HOn_post k l i

variable (u : Map φ M N)
variable {α : A →+* R.Sections} {β : B →+* P.Sections}
variable (h : φ.LiesOver σ α β)
include h

lemma semilinear_arrow :
    letI := M.scalar α
    letI := N.scalar β
    u.arrow.Semilinear σ :=
  u.semilinear_ab h

lemma HOn_smul (k : Sh.Piece f U V) (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.HOn k i (a • x) = σ a • u.HOn k i x :=
  letI := M.scalar α
  letI := N.scalar β
  (u.semilinear_arrow h).HOn_smul k i a x

def HOnLinear (k : Sh.Piece f U V) (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    M.HOn U i →ₛₗ[σ] N.HOn V i :=
  letI := M.scalar α
  letI := N.scalar β
  ⟨u.HOn k i, u.HOn_smul h k i⟩

lemma HOnLinear_apply (k : Sh.Piece f U V) (i : ℤ) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.HOnLinear h k i x = u.HOn k i x := rfl

lemma H_smul (i : ℤ) (a : A) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.H i (a • x) = σ a • u.H i x :=
  letI := M.scalar α
  letI := N.scalar β
  (u.semilinear_arrow h).H_smul i a x

def HLinear (i : ℤ) :
    letI := M.scalar α
    letI := N.scalar β
    M.H i →ₛₗ[σ] N.H i :=
  letI := M.scalar α
  letI := N.scalar β
  ⟨u.H i, u.H_smul h i⟩

lemma HLinear_apply (i : ℤ) (x) :
    letI := M.scalar α
    letI := N.scalar β
    u.HLinear h i x = u.H i x := rfl

end Map

/-! ### Finite direct sums -/

section
variable {ι : Type*} (D : ι → ModSh R)

section
variable [Fintype ι] [DecidableEq ι]

lemma sum_single_comp_proj :
    ∑ j, (single D j).comp (proj D j) = .id _ := by
  ext p x j
  simp

lemma piHOn_left (U : Sh S) (i : ℤ) (x : (pi D).HOn U i) :
    ∑ j, (single D j).HOn U i ((proj D j).HOn U i x) = x := by
  have e := congrArg (fun u => u.HOn U i x) (sum_single_comp_proj D)
  simpa only [Hom.sum_HOn, Hom.comp_HOn, Hom.id_HOn, AddMonoidHom.finsetSum_apply] using! e

lemma piHOn_right (U : Sh S) (i : ℤ) (x : ∀ j, (D j).HOn U i) (j : ι) :
    (proj D j).HOn U i (∑ k, (single D k).HOn U i (x k)) = x j := by
  rw [map_sum]
  simp only [← AddMonoidHom.comp_apply, ← Hom.comp_HOn]
  rw [Finset.sum_eq_single j]
  · have : (proj D j).comp (single D j) = .id _ := by ext; simp
    simp [this]
  · intro k _ h
    have : (proj D j).comp (single D k) = 0 := by ext; simp [h.symm]
    simp [this]
  · simp
end

variable [Finite ι]

def piHOn (U : Sh S) (i : ℤ) : (pi D).HOn U i ≃+ (∀ j, (D j).HOn U i) := by
  classical
  letI := Fintype.ofFinite ι
  exact {
    toFun x j := (proj D j).HOn U i x
    map_add' x y := funext (fun j => map_add ((proj D j).HOn U i) x y)
    invFun x := ∑ j, (single D j).HOn U i (x j)
    left_inv := piHOn_left D U i
    right_inv x := funext (piHOn_right D U i x) }

lemma piHOn_apply (U : Sh S) (i : ℤ) (x) (j : ι) :
    piHOn D U i x j = (proj D j).HOn U i x := rfl

def piH (i : ℤ) : (pi D).H i ≃+ (∀ j, (D j).H i) :=
  piHOn D (Sh.const S Unit) i

lemma piH_apply (i : ℤ) (x) (j : ι) :
    piH D i x j = (proj D j).H i x := rfl

lemma acyclicOn_pi (h : ∀ j, (D j).AcyclicOn U) : (pi D).AcyclicOn U := by
  intro i hi
  have := fun j => h j i hi
  exact (piHOn D U i).injective.subsingleton

lemma acyclic_pi (h : ∀ j, (D j).Acyclic) : (pi D).Acyclic := acyclicOn_pi D h

variable (α : A →+* R.Sections)

def piHOnLinear (U : Sh S) (i : ℤ) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    (pi D).HOn U i ≃ₗ[A] (∀ j, (D j).HOn U i) :=
  letI := (pi D).scalar α
  letI := fun j => (D j).scalar α
  { piHOn D U i with
    map_smul' a x := funext fun j => (proj D j).HOn_smul α U i a x }

def piHLinear (i : ℤ) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    (pi D).H i ≃ₗ[A] (∀ j, (D j).H i) :=
  piHOnLinear D α _ i

lemma piHLinear_apply (i : ℤ) (x) (j : ι) :
    letI := (pi D).scalar α
    letI := fun j => (D j).scalar α
    piHLinear D α i x j = (proj D j).H i x := rfl

variable {D} {E : ι → ModSh P}

lemma piMap_HOn (u : ∀ j, Map φ (D j) (E j)) (k : Sh.Piece f U V) (i : ℤ) (x) (j : ι) :
    piHOn E V i ((Map.piMap u).HOn k i x) j = (u j).HOn k i (piHOn D U i x j) := by
  have e : (Map.piMap u).postcomp (proj E j) = (u j).precomp (proj D j) := by ext; rfl
  rw [piHOn_apply, piHOn_apply, ← AddMonoidHom.comp_apply, ← Map.postcomp_HOn,
    e, Map.precomp_HOn, AddMonoidHom.comp_apply]

lemma piMap_H (u : ∀ j, Map φ (D j) (E j)) (i : ℤ) (x) (j : ι) :
    piH E i ((Map.piMap u).H i x) j = (u j).H i (piH D i x j) :=
  piMap_HOn u (.unit f _) i x j

end

/-! ### Isomorphisms -/

lemma Hom.bijective_HOn (u : M.Hom M') (U : Sh S)
    (h : ∀ p, U p → Bijective (u p)) (i : ℤ) :
    Bijective (u.HOn U i) :=
  u.ab.bijective_HOn U h i

lemma Hom.bijective_H (u : M.Hom M') (h : ∀ p, Bijective (u p)) (i : ℤ) :
    Bijective (u.H i) :=
  u.ab.bijective_H h i

lemma acyclicOn_iff_of_bijective (u : M.Hom M')
    (h : ∀ p, U p → Bijective (u p)) :
    M.AcyclicOn U ↔ M'.AcyclicOn U :=
  AbSh.acyclicOn_iff_of_bijective u.ab h

lemma acyclic_iff_of_bijective (u : M.Hom M')
    (h : ∀ p, Bijective (u p)) :
    M.Acyclic ↔ M'.Acyclic :=
  AbSh.acyclic_iff_of_bijective u.ab h

/-! ### Exact sequences -/

structure ShortExact (u : M.Hom M') (v : M'.Hom M'') : Prop where
  inj (p : S.pt) : Injective (u p)
  exact (p : S.pt) : Exact (u p) (v p)
  surj (p : S.pt) : Surjective (v p)

lemma Hom.shortExact_ker (u : M.Hom M') (h : ∀ p, Surjective (u p)) :
    ShortExact u.ker.subtype u where
  inj _ := Subtype.val_injective
  exact p x := ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩
  surj := h

lemma Sub.shortExact (D : M.Sub) : ShortExact D.subtype D.mkQ where
  inj _ := Subtype.val_injective
  exact p := by
    rw [LinearMap.exact_iff]
    rw [← Hom.ker_stalk, ← Hom.range_stalk, ker_mkQ, range_subtype]
  surj p := (D p).mkQ_surjective

namespace ShortExact

variable {u : M.Hom M'} {v : M'.Hom M''}
variable (s : ShortExact u v)
include s

lemma comp_eq_zero : v.comp u = 0 := by
  ext p x
  exact (s.exact p).apply_apply_eq_zero _

lemma ab : AbSh.ShortExact u.ab v.ab := ⟨s.inj, s.exact, s.surj⟩

/-- Boundary map (take differential of a lift in Godement cochains). -/
def connOn (U : Sh S) ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.HOn U i →+ M.HOn U j :=
  s.ab.connOn U h

def conn ⦃i j : ℤ⦄ (h : i + 1 = j) : M''.H i →+ M.H j :=
  s.ab.conn h

lemma lesOn (U : Sh S) : Cx.LES (u.HOn U) (v.HOn U) (s.connOn U) := s.ab.lesOn U

lemma les : Cx.LES u.H v.H s.conn := s.ab.les

variable {i j : ℤ}

section
variable (α : A →+* R.Sections)

lemma connOn_smul (U : Sh S) (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connOn U h (a • x) = a • s.connOn U h x :=
  letI := M.scalar α
  letI := M'.scalar α
  letI := M''.scalar α
  s.ab.connOn_smul (u.linear_ab α) (v.linear_ab α) U h a x

lemma conn_smul (h : i + 1 = j) (a : A) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.conn h (a • x) = a • s.conn h x :=
  s.connOn_smul α (Sh.const S Unit) h a x

def connOnLinear (U : Sh S) (h : i + 1 = j) :
    letI := M.scalar α
    letI := M''.scalar α
    M''.HOn U i →ₗ[A] M.HOn U j :=
  letI := M.scalar α
  letI := M''.scalar α
  ⟨s.connOn U h, s.connOn_smul α U h⟩

lemma connOnLinear_apply (U : Sh S) (h : i + 1 = j) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connOnLinear α U h x = s.connOn U h x := rfl

def connLinear (h : i + 1 = j) :
    letI := M.scalar α
    letI := M''.scalar α
    M''.H i →ₗ[A] M.H j :=
  letI := M.scalar α
  letI := M''.scalar α
  ⟨s.conn h, s.conn_smul α h⟩

lemma connLinear_apply (h : i + 1 = j) (x) :
    letI := M.scalar α
    letI := M''.scalar α
    s.connLinear α h x = s.conn h x := rfl

end

lemma mapsRes (k : U'.Hom U) :
    (s.lesOn U).Maps (s.lesOn U') (M.resH k) (M'.resH k) (M''.resH k) :=
  s.ab.mapsRes k

lemma connOn_res (k : U'.Hom U) (h : i + 1 = j) (x) :
    s.connOn U' h (M''.resH k i x) = M.resH k j (s.connOn U h x) :=
  s.ab.connOn_res k h x

section
variable {D : ModSh R} {D' : ModSh R} {D'' : ModSh R}
variable {u' : D.Hom D'} {v' : D'.Hom D''} (t : ShortExact u' v')
variable (a : M.Hom D) (b : M'.Hom D') (c : M''.Hom D'')
variable (hu : u'.comp a = b.comp u) (hv : v'.comp b = c.comp v)
include hu hv

lemma mapsOn (U : Sh S) :
    (s.lesOn U).Maps (t.lesOn U) (a.HOn U) (b.HOn U) (c.HOn U) :=
  s.ab.mapsOn t.ab a.ab b.ab c.ab (congrArg Hom.ab hu) (congrArg Hom.ab hv) U

lemma maps : s.les.Maps t.les a.H b.H c.H :=
  s.mapsOn t a b c hu hv (Sh.const S Unit)

lemma connOn_natural (U : Sh S) (h : i + 1 = j) (x) :
    t.connOn U h (c.HOn U i x) = a.HOn U j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsOn t a b c hu hv U).comm_δ h) x

lemma conn_natural (h : i + 1 = j) (x) :
    t.conn h (c.H i x) = a.H j (s.conn h x) :=
  DFunLike.congr_fun ((s.maps t a b c hu hv).comm_δ h) x

end

section
variable {N'' : ModSh P}
variable {u' : N.Hom N'} {v' : N'.Hom N''} (t : ShortExact u' v')
variable (a : Map φ M N) (b : Map φ M' N') (c : Map φ M'' N'')
variable (hu : a.postcomp u' = b.precomp u) (hv : b.postcomp v' = c.precomp v)
include hu hv

omit s hv in
lemma arrow_square : u'.ab.arrow.comp a.arrow = b.arrow.comp u.ab.arrow := by
  refine AbSh.Arrow.ext_apply ((Geom.comp_id f).trans (Geom.id_comp f).symm) ?_
  intro p _ x
  exact congrArg (fun w => w.stalk p x) hu

lemma mapsArrowOn (k : Sh.Piece f U V) :
    (s.lesOn U).Maps (t.lesOn V) (a.HOn k) (b.HOn k) (c.HOn k) :=
  s.ab.mapsArrowOn t.ab a.arrow b.arrow c.arrow (arrow_square a b hu) (arrow_square b c hv)
    k k k (fun _ _ _ => rfl) (fun _ _ _ => rfl)

lemma mapsArrow : s.les.Maps t.les a.H b.H c.H :=
  s.mapsArrowOn t a b c hu hv (.unit f (Sh.const T Unit))

lemma connOn_arrow (k : Sh.Piece f U V) (h : i + 1 = j) (x) :
    t.connOn V h (c.HOn k i x) = a.HOn k j (s.connOn U h x) :=
  DFunLike.congr_fun ((s.mapsArrowOn t a b c hu hv k).comm_δ h) x

lemma conn_arrow (h : i + 1 = j) (x) :
    t.conn h (c.H i x) = a.H j (s.conn h x) :=
  DFunLike.congr_fun ((s.mapsArrow t a b c hu hv).comm_δ h) x

end

lemma acyclicOn_mid (l : M.AcyclicOn U) (r : M''.AcyclicOn U) : M'.AcyclicOn U :=
  s.ab.acyclicOn_mid l r

lemma acyclicOn_right (l : M.AcyclicOn U) (m : M'.AcyclicOn U) : M''.AcyclicOn U :=
  s.ab.acyclicOn_right l m

lemma acyclic_mid (l : M.Acyclic) (r : M''.Acyclic) : M'.Acyclic :=
  s.ab.acyclic_mid l r

lemma acyclic_right (l : M.Acyclic) (m : M'.Acyclic) : M''.Acyclic :=
  s.ab.acyclic_right l m

lemma surjective_sections (h : M.Acyclic) : Surjective v.sections :=
  s.ab.surjective_onSection_of_acyclicOn h

lemma surjective_sec (U : S.Obj) (h : M.AcyclicOn (S.yon U)) : Surjective (v.sec U) :=
  s.ab.surjective_onSection_of_acyclicOn h

end ShortExact

end ModSh
end OAI.NumberTheory.Transcendence
