module

public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.Probe.Monom.Count
public import OAI.NumberTheory.Langlands.Jaw
import OAI.NumberTheory.Langlands.DG.DiagZero
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Slab probes

Mark all Koszul cubes contained in a set of labels. Inclusion API.
Integer case: properness and free diagrams.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

namespace Slab

open SubLine

variable (d : ι → ℕ) (s : Set (ι → G))

/-- Cube fits in the slab. -/
def Fits (x : ι → G) (i : ι) (h : G) : Prop :=
  ∀ v, Koszul.level d x i h v ∈ s

/-- Cube functor. -/
abbrev cube (x : ι → G) (i : ι) {h : G} (hh : 0 ≤ h) (fits : Fits d s x i h) :=
  FullDom.lift (p := fun l : Line G d => l.level ∈ s) (koszul d x i hh) fits

def spec : KillSpec (cpx (SubLine d s)) where
  rel c := ∃ x i h, ∃ hh : 0 ≤ h, ∃ fit, c = Cube.tot (cube d s x i hh fit)

abbrev shape := (spec d s).shape

abbrev cat (T : DGCat) := shape d s ⤇ T

lemma admits : (spec d s).Admits (Probe.spec G d) (inc d s) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,i,h,hh,fit,rfl⟩
  rw [Cube.map_tot]
  exact ⟨x,i,h,hh,rfl⟩

abbrev inclusion := (admits d s).map

abbrev res (T : DGCat) : Strict (Probe.cat G d T) (cat d s T) :=
  (inclusion d s).pull T

abbrev corners (T : DGCat) := (spec d s).skeleton T


lemma restrict_skeleton (T : DGCat) :
    restrict d s T = (lin.restrict (inc d s) T).comp ((Probe.spec G d).skeleton T) := by
  rw [restrict, SubLine.inclusion, Strict.comp_bar, ← Shape.Hom.comp_assoc,
    Shape.Hom.comp_pull]

lemma corners_res (T : DGCat) : (corners d s T).comp (res d s T) = restrict d s T := by
  rw [restrict_skeleton]
  exact (admits d s).skeleton_pull T

variable {s} {t u : Set (ι → G)}

lemma inside (sub : s ⊆ t) : (spec d s).Admits (spec d t) (widen d sub) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,i,h,hh,fit,rfl⟩
  rw [Cube.map_tot]
  exact ⟨x,i,h,hh,fun v => sub (fit v),rfl⟩

abbrev inward (sub : s ⊆ t) := (inside d sub).map

lemma inward_trans (p : s ⊆ t) (q : t ⊆ u) :
    inward d (p.trans q) = (inward d q).comp (inward d p) :=
  (inside d p).map_trans (inside d q)

lemma inclusion_inward (p : s ⊆ t) : (inclusion d t).comp (inward d p) = inclusion d s :=
  ((inside d p).map_trans (admits d t)).symm

lemma inward_id : inward d (s := s) .rfl = .id _ :=
  KillSpec.Admits.map_id (spec d s).admits_id

abbrev narrow (p : s ⊆ t) (T : DGCat) : Strict (cat d t T) (cat d s T) :=
  (inward d p).pull T

lemma corners_narrow (p : s ⊆ t) (T : DGCat) :
    (corners d s T).comp (narrow d p T) = (trim d p T).comp (corners d t T) :=
  (inside d p).skeleton_pull T

variable (T : DGCat)

lemma narrow_res (p : s ⊆ t) :
    (narrow d p T).comp (res d t T) = res d s T := by
  rw [narrow, res, ← Shape.Hom.comp_pull, inclusion_inward]

lemma narrow_trans (p : s ⊆ t) (q : t ⊆ u) :
    narrow d (p.trans q) T = (narrow d p T).comp (narrow d q T) := by
  rw [narrow, inward_trans, Shape.Hom.comp_pull]

variable {T}

abbrev view (p : s ⊆ t) (T : DGCat) : Strict (cat d t T) (SubLine.cat d s T) :=
  (trim d p T).comp (corners d t T)

lemma view_narrow (p : s ⊆ t) (q : t ⊆ u) (T : DGCat) :
    (view d p T).comp (narrow d q T) = view d (p.trans q) T := by
  rw [view, Strict.comp_assoc, corners_narrow, ← Strict.comp_assoc, ← trim_trans]

lemma view_res (p : s ⊆ t) (T : DGCat) :
    (view d p T).comp (res d t T) = restrict d s T := by
  rw [view, Strict.comp_assoc, corners_res, trim_restrict]

end Slab

namespace Koszul

variable (d : ι → ℕ) (x : ι → G) (i : ι) (h : G)

omit [LinearOrder G] [IsOrderedAddMonoid G] in
lemma initial : level d x i h (fun _ => false) = x := by simp [level,weight]

omit [LinearOrder G] [IsOrderedAddMonoid G] in
lemma terminal :
    level d x i h (fun _ => true) = x + axis i ((d i + 1) • h) := by
  simp [level,weight]

end Koszul

namespace SubLine

variable {d : ι → ℕ} {s : Set (ι → G)}

/-- Monomial basis. -/
def basis (x y : SubLine d s) : Module.Basis (Monom d x.level y.level) ℚ (x ⟶ y) :=
  Module.Basis.ofRepr Line.coeff

lemma basis_apply (x y : SubLine d s) (m) : basis x y m = edge x y m :=
  (basis x y).repr.injective (by rw [Module.Basis.repr_self]; rfl)

lemma one (x : SubLine d s) : Function.Bijective (fun q : ℚ => q • 𝟙 x) := by
  let f := (basis x x).repr
  have test (q : ℚ) : (f (q • 𝟙 x)) (.id d x.level) = q := by
    rw [map_smul, Finsupp.smul_apply]
    change q • ((Finsupp.single (Monom.id d x.level) (1 : ℚ)) _) = q
    rw [Finsupp.single_eq_same, smul_eq_mul, mul_one]
  constructor
  · intro q r h
    dsimp only at h
    rw [← test q,h,test]
  intro g
  refine ⟨f g (.id d x.level),f.injective ?_⟩
  ext; exact test _

lemma no_hom (x y : SubLine d s) (no : ¬ x.level ≤ y.level) : Subsingleton (x ⟶ y) := by
  refine ⟨fun _ _ => (basis x y).repr.injective ?_⟩
  ext m
  exact (no m.le).elim

variable (d) {s t : Set (ι → ℤ)}

/-- Points indexed by members. -/
abbrev pick (p : s ⊆ t) (x : s) : SubLine d t := mk d x (p x.2)

lemma pick_all : Function.Surjective (pick d (s := s) .rfl) :=
  fun x => ⟨⟨_,x.2⟩,rfl⟩

variable [Finite ι]

lemma proper (s : Set (ι → ℤ)) : lin.Proper (SubLine d s) :=
  fun x y => Module.Finite.of_basis (basis x y)

lemma ordered (p : s ⊆ t) : lin.Ordered (pick d p) where
  proper := proper d t
  one _ := one _
  zero i j := no_hom (pick d p i) (pick d p j)

end SubLine

variable (d : ι → ℕ) (a : ι → ℤ)

/-- Last point of a box. -/
def lid : ι → ℤ := fun i => a i + d i

lemma box_eq : box d a = Set.Icc a (lid d a) :=
  Set.ext fun _ => forall_and

lemma box_first : a ∈ box d a := fun i => ⟨le_rfl, by simp⟩
lemma box_last : lid d a ∈ box d a := fun i => ⟨(box_first d a i).2,le_rfl⟩

instance [Finite ι] : Finite (box d a) := by
  classical
  let := Fintype.ofFinite ι
  rw [box_eq]
  exact Set.finite_Icc _ _

namespace Slab

open SubLine

universe u

variable {d a}
  [MoritaLaw] [VertexLaw.{u}] [Finite ι]
  {T : DGCat.{u}} [Stable T] {s : Set (ι → ℤ)}

lemma freeAt (p : box d a ⊆ s) (early : s ⊆ Set.Ici a) (y : box d a) :
    (spec d s).FreeAt T (pick d p y) := by
  refine (spec d s).freeAt_of_split (proper d s) _ (SubLine.one _) ?_
  rintro _ ⟨x,i,h,hh,fit,rfl⟩
  have ax : a ≤ x := early (Koszul.initial d x i h ▸ fit (fun _ => false))
  exact ⟨_,_,false,rfl,Koszul.split_out d x i hh y
    ((y.2 i).2.trans (add_le_add_left (ax i) _))⟩

lemma cofreeAt (p : box d a ⊆ s) (late : s ⊆ Set.Iic (lid d a)) (y : box d a) :
    (spec d s).CofreeAt T (pick d p y) := by
  refine (spec d s).cofreeAt_of_split (proper d s) _ (SubLine.one _) ?_
  rintro _ ⟨x,i,h,hh,fit,rfl⟩
  have ax : x i + (d i + 1 : ℤ) * h ≤ a i + d i := by
    have v := late (fit (fun _ => true)) i
    simpa [Koszul.terminal,lid] using v
  exact ⟨_,_,true,rfl,Koszul.split_in d x i hh y
    (ax.trans (add_le_add_left (y.2 i).1 _))⟩

open CategoryTheory.Limits

variable (T)

/-- Box values detect zeros. -/
def Sees (p : box d a ⊆ s) : Prop :=
  ∀ X : Diag (shape d s) T,
    (∀ y, IsZero (X.ob ((spec d s).corner (pick d p y)))) →
    ∀ l, IsZero (X.ob ((spec d s).corner l))

variable {T} {p : box d a ⊆ s}

omit [VertexLaw.{u}] in
lemma Sees.frame (v : Sees T p) : lin.Frame (corners d s T) (pick d p) where
  toOrdered := ordered d p
  ff X Y := ((spec d s).qff_skeleton T).bijective X Y
  detects X h := by
    have z : IsZero ((corners d s T).obj X) := Diag.isZero_of_ob (v X h)
    exact (IsZero.iff_id_eq_zero X).mpr
      ((((spec d s).qff_skeleton T).bijective X X).1 (z.eq_of_src ..))

variable {t u : Set (ι → ℤ)}

omit [Finite ι] [MoritaLaw] [VertexLaw.{u}] in
private lemma widen_bij (q : t ⊆ s) (x y) :
    Function.Bijective ((widen d q).map (X := x) (Y := y)) :=
  Function.bijective_id

lemma Sees.left (v : Sees T p) (early : s ⊆ Set.Ici a) :
    lin.LeftFrame (corners d s T) (pick d p) where
  toFrame := v.frame
  free := freeAt p early

lemma Sees.equivalence_left (v : Sees T p) (early : s ⊆ Set.Ici a) :
    (view d p T).h.IsEquivalence :=
  lin.LeftFrame.equivalence (j := pick d .rfl) (widen d p) (v.left early)
    (ordered d .rfl) (pick_all d) (widen_bij p)

lemma Sees.lan (v : Sees T p) (early : s ⊆ Set.Ici a)
    (tu : u ⊆ t) (ts : t ⊆ s) (pu : box d a ⊆ u)
    (X : (cat d s T).Obj) (Y : (SubLine.cat d t T).Obj) :
    BijHom (trim d tu T).h ((view d ts T).obj X) Y := by
  have v' : lin.FreeSpan (view d ts T) (pick d (pu.trans tu)) :=
    lin.FreeSpan.restrict (widen d ts) (v.left early).spans (widen_bij ts)
  exact lin.FreeSpan.bij (j := pick d pu) (widen d tu) v' (proper d t)
    (proper d u) (widen_bij tu) X Y


lemma Sees.right (v : Sees T p) (late : s ⊆ Set.Iic (lid d a)) :
    lin.RightFrame (corners d s T) (pick d p) where
  toFrame := v.frame
  cofree := cofreeAt p late

lemma Sees.equivalence_right (v : Sees T p) (late : s ⊆ Set.Iic (lid d a)) :
    (view d p T).h.IsEquivalence :=
  lin.RightFrame.equivalence (j := pick d .rfl) (widen d p) (v.right late)
    (ordered d .rfl) (pick_all d) (widen_bij p)

lemma Sees.ran (v : Sees T p) (late : s ⊆ Set.Iic (lid d a))
    (tu : u ⊆ t) (ts : t ⊆ s) (pu : box d a ⊆ u)
    (X : (cat d s T).Obj) (Y : (SubLine.cat d t T).Obj) :
    BijHom (trim d tu T).h Y ((view d ts T).obj X) := by
  have v' : lin.CofreeSpan (view d ts T) (pick d (pu.trans tu)) :=
    lin.CofreeSpan.restrict (widen d ts) (v.right late).spans (widen_bij ts)
  exact lin.CofreeSpan.bij (j := pick d pu) (widen d tu) v' (proper d t)
    (proper d u) (widen_bij tu) X Y

end Slab
end OAI.NumberTheory.Langlands.Probe
