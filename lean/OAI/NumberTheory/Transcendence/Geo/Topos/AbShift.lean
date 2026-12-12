module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

/-!
# Translating single coefficients

If the coefficient complex presents an abelian sheaf A in degree m,
its cohomology in degree j=i+m identifies naturally with `A.H i`.
The convention is **column-wise translation with no sign**, as
appropriate for our horizontal-first cochain towers. (The vertical
differentials are zero; we change internal degree without altering
the horizontal indices or cochain entries.)

API for `A.single m`:

* `A.shiftEquivOn U (h : i + m = j)`, codomain `A.HOn U i`
* `A.shiftEquiv (h : i + m = j)`, codomain `A.H i`
* `A.acyclicOn_iff_qiso U m` and `A.acyclic_iff_qiso m` for
  the augmentation from sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Function

variable {S : Site} {T : Site}
variable {U : Sh S} {V : Sh T} {U' : Sh S}
variable {A : AbSh S} {B : AbSh T} {A' : AbSh S}
variable {X : CxSh S} {Y : CxSh T} {X' : CxSh S}
variable {i j i' j' m : ℤ} {K : Type*} [Ring K]

namespace CxSh.AsSingle
variable (a : X.AsSingle m A)

def shiftEntry (U : Sh S) (h : i + m = j) :
    (X.cochains U).E j ≃+ ((A.single 0).cochains U).E i :=
  if e : i < 0 then
    letI := (A.asSingle 0).subsingleton U e
    letI := a.subsingleton U (i := j) (by omega)
    AddEquiv.ofBijective (0 : _ →+ _) ⟨fun _ _ _ => Subsingleton.elim ..,
      fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  else
    (a.col U i.toNat (by omega)).trans
      ((A.asSingle 0).col U i.toNat (by omega)).symm

lemma col_shiftEntry (n : ℕ) (e : n + (0 : ℤ) = i) (h : i + m = j)
    (x : (X.cochains U).E j) :
    (A.asSingle 0).col U n e (a.shiftEntry U h x) = a.col U n (by omega) x := by
  obtain rfl : n = i.toNat := by omega
  rw [shiftEntry, dite_eq_right (by omega), AddEquiv.trans_apply, AddEquiv.apply_symm_apply]

lemma shiftEntry_d (h : i + m = j) (e : i + 1 = i') (g : j + 1 = j')
    (x : (X.cochains U).E j) :
    a.shiftEntry U (by omega) ((X.cochains U).d g x) =
      ((A.single 0).cochains U).d e (a.shiftEntry U h x) := by
  by_cases hi : i < 0
  · have := a.subsingleton U (i := j) (by omega)
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
  · apply ((A.asSingle 0).col U (i.toNat+1) (by omega)).injective
    rw [col_shiftEntry, a.col_d _ (by omega),
      (A.asSingle 0).col_d _ (by omega), col_shiftEntry]

lemma cycle_shiftEntry (h : i + m = j) (x : (X.cochains U).E j) :
    ((A.single 0).cochains U).Cycle (a.shiftEntry U h x) ↔
      (X.cochains U).Cycle x := by
  rw [Cx.cycle_iff rfl, ← a.shiftEntry_d h rfl rfl, map_eq_zero_iff _ (AddEquiv.injective _)]
  rfl

lemma bdry_shiftEntry (h : i + m = j) (x : (X.cochains U).E j) :
    ((A.single 0).cochains U).Bdry (a.shiftEntry U h x) ↔
      (X.cochains U).Bdry x := by
  have e : (i - 1) + m = (j - 1) := by omega
  rw [Cx.bdry_iff (sub_add_cancel i 1), Cx.bdry_iff (sub_add_cancel j 1)]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := (a.shiftEntry U e).surjective y
    exact ⟨z,(a.shiftEntry U h).injective (by rw [← hy, shiftEntry_d])⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(a.shiftEntry_d e (sub_add_cancel i 1) _ z).symm⟩

def shiftHom (U : Sh S) (h : i + m = j) : (X.cochains U).H j →+ A.HOn U i :=
  (X.cochains U).desc
    (fun x => ((A.single 0).cochains U).cl (a.shiftEntry U h x))
    (fun _ _ hx hy => by
      rw [map_add, Cx.cl_add ((a.cycle_shiftEntry h _).2 hx) ((a.cycle_shiftEntry h _).2 hy)])
    (fun _ hx => by
      have e := (a.bdry_shiftEntry h _).2 hx
      exact (Cx.cl_eq_zero e.cycle).2 e)

lemma shiftHom_cl (h : i + m = j) {x : (X.cochains U).E j} (hx : (X.cochains U).Cycle x) :
    a.shiftHom U h ((X.cochains U).cl x) =
      ((A.single 0).cochains U).cl (a.shiftEntry U h x) :=
  Cx.desc_cl _ _ _ hx

def shiftEquivOn (U : Sh S) (h : i + m = j) :
    (X.cochains U).H j ≃+ A.HOn U i :=
  AddEquiv.ofBijective (a.shiftHom U h) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x => ?_
      obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
      rw [shiftHom_cl _ _ hx, Cx.cl_eq_zero ((a.cycle_shiftEntry h x).2 hx),
        bdry_shiftEntry, Cx.cl_eq_zero hx]
      exact id
    · intro y
      obtain ⟨y,hy,rfl⟩ := Cx.cl_surj y
      obtain ⟨x,rfl⟩ := (a.shiftEntry U h).surjective y
      exact ⟨_,a.shiftHom_cl h ((a.cycle_shiftEntry h _).1 hy)⟩)

lemma shiftEquivOn_cl (h : i + m = j) {x : (X.cochains U).E j} (hx : (X.cochains U).Cycle x) :
    a.shiftEquivOn U h ((X.cochains U).cl x) =
      ((A.single 0).cochains U).cl (a.shiftEntry U h x) :=
  a.shiftHom_cl h hx

lemma shiftEntry_smul [X.Scalar K] [A.Scalar K] (hlin : a.val.Linear K)
    (h : i + m = j) (r : K) (x : (X.cochains U).E j) :
    a.shiftEntry U h (r • x) = r • a.shiftEntry U h x := by
  by_cases hi : i < 0
  · exact ((A.asSingle 0).subsingleton U hi).allEq ..
  · apply ((A.asSingle 0).col U i.toNat (by omega)).injective
    rw [col_shiftEntry, (A.asSingle 0).col_smul AbSh.asSingle_val_linear, col_shiftEntry,
      a.col_smul hlin]

lemma shiftEquivOn_smul [X.Scalar K] [A.Scalar K] (hlin : a.val.Linear K)
    (h : i + m = j) (r : K) (x : (X.cochains U).H j) :
    a.shiftEquivOn U h (r • x) = r • a.shiftEquivOn U h x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [← Cx.cl_smul _ hx, shiftEquivOn_cl _ _ (hx.smul r), shiftEquivOn_cl _ _ hx,
    shiftEntry_smul _ hlin, Cx.cl_smul _ ((a.cycle_shiftEntry h x).2 hx)]

section
variable (b : Y.AsSingle m B) (f : X.Arrow Y) (u : A.Arrow B)
variable (hu : b.val.arrow.comp (f.term m) = u.comp a.val.arrow)
variable (k : Sh.Piece f.base U V) (l : Sh.Piece u.base U V)
variable (hk : ∀ p (e : f.base p = u.base p) x, e ▸ k.app p x = l.app p x)
include hu hk

lemma shiftEntry_arrow (h : i + m = j) (x) :
    b.shiftEntry V h ((f.onCochains k).f j x) =
      ((u.single 0).onCochains l).f i (a.shiftEntry U h x) := by
  by_cases hi : i < 0
  · exact ((B.asSingle 0).subsingleton V hi).allEq ..
  · apply ((B.asSingle 0).col V i.toNat (by omega)).injective
    rw [col_shiftEntry, AbSh.asSingle_col_arrow, col_shiftEntry,
      a.col_arrow b f u hu k l hk]

lemma shiftEquivOn_arrow (h : i + m = j) (x) :
    b.shiftEquivOn V h ((f.onCochains k).H j x) =
      u.HOn l i (a.shiftEquivOn U h x) := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, shiftEquivOn_cl _ _ (hx.map _), shiftEquivOn_cl _ _ hx,
    a.shiftEntry_arrow b f u hu k l hk, AbSh.Arrow.HOn,
    Cx.Hom.H_cl _ ((a.cycle_shiftEntry h x).2 hx)]

end

section
variable (b : X'.AsSingle m A') (f : X.Hom X') (u : A.Hom A')
variable (hu : b.val.comp (f.term m) = u.comp a.val)
include hu

lemma shiftEntry_hom (h : i + m = j) (x : (X.cochains U).E j) :
    b.shiftEntry U h ((f.onCochains U).f j x) =
      ((u.single 0).onCochains U).f i (a.shiftEntry U h x) := by
  by_cases hi : i < 0
  · exact ((A'.asSingle 0).subsingleton U hi).allEq ..
  · apply ((A'.asSingle 0).col U i.toNat (by omega)).injective
    rw [col_shiftEntry, AbSh.asSingle_col_hom, col_shiftEntry, a.col_hom b f u hu]

lemma shiftEquivOn_hom (h : i + m = j) (x : (X.cochains U).H j) :
    b.shiftEquivOn U h ((f.onCochains U).H j x) =
      u.HOn U i (a.shiftEquivOn U h x) := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ hx, shiftEquivOn_cl _ _ (hx.map _), shiftEquivOn_cl _ _ hx,
    a.shiftEntry_hom b f u hu, AbSh.Hom.HOn,
    Cx.Hom.H_cl _ ((a.cycle_shiftEntry h x).2 hx)]

end

lemma shiftEquivOn_res (k : U'.Hom U) (h : i + m = j) (x) :
    a.shiftEquivOn U' h ((X.god.res k).H j x) =
      A.resH k i (a.shiftEquivOn U h x) := by
  have e : a.val.arrow.comp ((Arrow.id X).term m) = (AbSh.Arrow.id A).comp a.val.arrow :=
    (AbSh.Arrow.comp_id _).trans (AbSh.Arrow.id_comp _).symm
  rw [← Arrow.id_onCochains_ofHom, ← AbSh.Arrow.id_HOn_ofHom]
  exact a.shiftEquivOn_arrow a _ _ e _ _ (fun _ _ _ => rfl) h x

lemma shiftEntry_into (s : (X.sectionCx U).E m) :
    a.shiftEntry U (zero_add m) ((X.intoCochains U).f m s) =
      ((A.single 0).intoCochains U).f 0
        ((AbSh.single.mk 0 A).onSection U (a.val.onSection U s)) := by
  apply ((A.asSingle 0).col U 0 (by simp)).injective
  rw [col_shiftEntry, col_into, col_into]
  rfl

lemma cycle_section (a : X.AsSingle m A) (s : (X.sectionCx U).E m) :
    (X.sectionCx U).Cycle s :=
  section_ext fun p _ => (a.off p _ (by omega)).allEq ..

lemma shiftEquivOn_into (s : (X.sectionCx U).E m) :
    a.shiftEquivOn U (zero_add m)
        ((X.cochains U).cl ((X.intoCochains U).f m s)) =
      A.hZeroOn U (a.val.onSection U s) := by
  rw [shiftEquivOn_cl _ _ ((a.cycle_section s).map _), shiftEntry_into]
  exact (A.sectionEquivOn_apply U 0 _).symm

lemma section_H_subsingleton (a : X.AsSingle m A) (U : Sh S) (h : j ≠ m) :
    Subsingleton ((X.sectionCx U).H j) := by
  have : Subsingleton ((X.sectionCx U).E j) :=
    ⟨fun _ _ => section_ext fun p _ => (a.off p j h).allEq ..⟩
  infer_instance

lemma acyclicOn_iff_qiso (a : X.AsSingle m A) (U : Sh S) :
    A.AcyclicOn U ↔ (X.intoCochains U).Qiso := by
  constructor
  · intro h j
    by_cases e : j = m
    · subst j
      exact intoCochains_bijective_H a.isGE U
    · have := a.section_H_subsingleton U e
      have := h.subsingleton (show j - m ≠ 0 by omega)
      have := (a.shiftEquivOn U (sub_add_cancel j m)).injective.subsingleton
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · intro h i hi
    have := a.section_H_subsingleton U (show i + m ≠ m by omega)
    exact ((a.shiftEquivOn U (i := i) rfl).surjective.comp (h (i + m)).2).subsingleton

end CxSh.AsSingle

namespace AbSh

def shiftEquivOn (A : AbSh S) (U : Sh S) (h : i + m = j) :
    ((A.single m).cochains U).H j ≃+ A.HOn U i :=
  (A.asSingle m).shiftEquivOn U h

def shiftEquiv (A : AbSh S) (h : i + m = j) :
    (A.single m).Rsections.H j ≃+ A.H i :=
  A.shiftEquivOn _ h

lemma shiftEquivOn_cl (h : i + m = j) {x : ((A.single m).cochains U).E j}
    (hx : ((A.single m).cochains U).Cycle x) :
    A.shiftEquivOn U h (((A.single m).cochains U).cl x) =
      ((A.single 0).cochains U).cl ((A.asSingle m).shiftEntry U h x) :=
  (A.asSingle m).shiftEquivOn_cl h hx

@[simp] lemma shiftEquivOn_smul [A.Scalar K] (U : Sh S) (h : i + m = j) (r : K) (x) :
    A.shiftEquivOn U h (r • x) = r • A.shiftEquivOn U h x :=
  (A.asSingle m).shiftEquivOn_smul asSingle_val_linear h r x

@[simp] lemma shiftEquiv_smul [A.Scalar K] (h : i + m = j) (r : K) (x) :
    A.shiftEquiv h (r • x) = r • A.shiftEquiv h x :=
  shiftEquivOn_smul _ h r x

lemma shiftEquivOn_res (A : AbSh S) (k : U'.Hom U) (h : i + m = j) (x) :
    A.shiftEquivOn U' h (((A.single m).god.res k).H j x) =
      A.resH k i (A.shiftEquivOn U h x) :=
  (A.asSingle m).shiftEquivOn_res k h x

lemma Arrow.shiftEquivOn (f : A.Arrow B) (k : Sh.Piece f.base U V)
    (h : i + m = j) (x) :
    B.shiftEquivOn V h (((f.single m).onCochains k).H j x) =
      f.HOn k i (A.shiftEquivOn U h x) :=
  (A.asSingle m).shiftEquivOn_arrow _ _ _ (asSingle_arrow f m) k k
    (fun _ _ _ => rfl) h x

lemma Arrow.shiftEquiv (f : A.Arrow B) (h : i + m = j) (x) :
    B.shiftEquiv h ((f.single m).rg.H j x) = f.H i (A.shiftEquiv h x) :=
  f.shiftEquivOn _ h x

lemma Hom.shiftEquivOn (f : A.Hom A') (U : Sh S) (h : i + m = j) (x) :
    A'.shiftEquivOn U h (((f.single m).onCochains U).H j x) =
      f.HOn U i (A.shiftEquivOn U h x) :=
  (A.asSingle m).shiftEquivOn_hom _ _ _ (asSingle_hom f m) h x

lemma Hom.shiftEquiv (f : A.Hom A') (h : i + m = j) (x) :
    A'.shiftEquiv h ((f.single m).rg.H j x) = f.H i (A.shiftEquiv h x) :=
  f.shiftEquivOn _ h x

@[simp] lemma shiftEquivOn_sectionEquivOn (A : AbSh S) (U : Sh S) (m : ℤ) (s) :
    A.shiftEquivOn U (zero_add m) (A.sectionEquivOn U m s) = A.hZeroOn U s := by
  rw [sectionEquivOn_apply]
  exact (A.asSingle m).shiftEquivOn_into _

@[simp] lemma shiftEquiv_sectionEquiv (A : AbSh S) (m : ℤ) (s) :
    A.shiftEquiv (zero_add m) (A.sectionEquiv m s) = A.hZero s :=
  A.shiftEquivOn_sectionEquivOn (Sh.const S Unit) m s

@[simp] lemma shiftEquivOn_zero (A : AbSh S) (U : Sh S) (i : ℤ) (x) :
    A.shiftEquivOn U (add_zero i) x = x := by
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
  rw [shiftEquivOn_cl _ hx]
  congr 1
  by_cases hi : i < 0
  · exact ((A.asSingle 0).subsingleton U hi).allEq ..
  · apply ((A.asSingle 0).col U i.toNat (by omega)).injective
    rw [CxSh.AsSingle.col_shiftEntry]

@[simp] lemma shiftEquiv_zero (A : AbSh S) (i : ℤ) (x) :
    A.shiftEquiv (add_zero i) x = x :=
  A.shiftEquivOn_zero _ i x

lemma acyclicOn_iff_qiso (A : AbSh S) (U : Sh S) (m : ℤ) :
    A.AcyclicOn U ↔ ((A.single m).intoCochains U).Qiso :=
  (A.asSingle m).acyclicOn_iff_qiso U

lemma acyclic_iff_qiso (A : AbSh S) (m : ℤ) :
    A.Acyclic ↔ (A.single m).intoRsections.Qiso :=
  A.acyclicOn_iff_qiso _ m

end AbSh
end OAI.NumberTheory.Transcendence
