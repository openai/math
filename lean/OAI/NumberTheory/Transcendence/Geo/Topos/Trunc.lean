module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.Subcomplex
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Truncations for complexes of sheaves

Follows `Cx.Trunc`, by lifting results on stalks.

* `X.truncLE n` clever ≤ n as subcomplex; `X.truncGE n` clever ≥
  as quotient by `X.truncGEKer n`. `truncLE.shortExact`:
  `0 → (X.truncGEKer n).cx → (X.truncLE n).cx → (X.H n).single n → 0`.
  `truncGEKer.qiso_inclusion`: clever ≤ n−1 to that kernel.
* `X.cut n` stupid ≥; quotient the stupid <. `cut.shortExact`
  with `(X.term n).single n`.
* Functorial via `f.restrict (...mapsTo f n)` etc. on arrows; on
  ordinary homs, `...mapsTo'`. All compatible with scalar actions.
-/

@[expose] public section

noncomputable section
open Function

namespace OAI.NumberTheory.Transcendence

variable {S : Site} {T : Site}

namespace CxSh

variable {X : CxSh S} {X' : CxSh S} {Y : CxSh T}
variable {i j n : ℤ} {K : Type*} [Ring K]

def IsLE (X : CxSh S) (n : ℤ) : Prop := ∀ p, (X.stalk p).IsLE n
def IsHLE (X : CxSh S) (n : ℤ) : Prop := ∀ p, (X.stalk p).IsHLE n
def IsHGE (X : CxSh S) (n : ℤ) : Prop := ∀ p, (X.stalk p).IsHGE n

def BoundedAbove (X : CxSh S) : Prop := ∃ n, X.IsLE n
def Bounded (X : CxSh S) : Prop := X.BoundedBelow ∧ X.BoundedAbove
def HBoundedBelow (X : CxSh S) : Prop := ∃ n, X.IsHGE n
def HBoundedAbove (X : CxSh S) : Prop := ∃ n, X.IsHLE n
def HBounded (X : CxSh S) : Prop := X.HBoundedBelow ∧ X.HBoundedAbove

lemma IsLE.boundedAbove (h : X.IsLE n) : X.BoundedAbove := ⟨n,h⟩
lemma IsHLE.hBoundedAbove (h : X.IsHLE n) : X.HBoundedAbove := ⟨n,h⟩
lemma IsHGE.hBoundedBelow (h : X.IsHGE n) : X.HBoundedBelow := ⟨n,h⟩

lemma IsLE.H (h : X.IsLE n) : X.IsHLE n := fun p => (h p).H
lemma IsGE.H (h : X.IsGE n) : X.IsHGE n := fun p => (h p).H

lemma BoundedAbove.hBoundedAbove (h : X.BoundedAbove) : X.HBoundedAbove :=
  h.imp fun _ hi => hi.H
lemma BoundedBelow.hBoundedBelow (h : X.BoundedBelow) : X.HBoundedBelow :=
  h.imp fun _ hi => hi.H
lemma Bounded.hBounded (h : X.Bounded) : X.HBounded :=
  ⟨h.1.hBoundedBelow, h.2.hBoundedAbove⟩

lemma IsLE.sectionCx (h : X.IsLE n) (U : Sh S) :
    (X.sectionCx U).IsLE n :=
  fun i hi => ⟨fun _ _ => section_ext fun p _ => (h p i hi).elim ..⟩

namespace Subcomplex

variable (A : X.Subcomplex)

lemma isLE_cx (h : X.IsLE n) : A.cx.IsLE n :=
  fun p i hi => have := h p i hi; (A.ι_injective p i).subsingleton

lemma isLE_quot (h : X.IsLE n) : A.quot.IsLE n :=
  fun p i hi => have := h p i hi; (A.π_surjective p i).subsingleton

lemma boundedAbove_cx (h : X.BoundedAbove) : A.cx.BoundedAbove :=
  h.imp fun _ => A.isLE_cx

lemma boundedAbove_quot (h : X.BoundedAbove) : A.quot.BoundedAbove :=
  h.imp fun _ => A.isLE_quot

lemma boundedBelow_cx (h : X.BoundedBelow) : A.cx.BoundedBelow :=
  h.imp fun _ => A.isGE_cx

lemma boundedBelow_quot (h : X.BoundedBelow) : A.quot.BoundedBelow :=
  h.imp fun _ => A.isGE_quot

lemma bounded_cx (h : X.Bounded) : A.cx.Bounded :=
  ⟨A.boundedBelow_cx h.1, A.boundedAbove_cx h.2⟩

lemma bounded_quot (h : X.Bounded) : A.quot.Bounded :=
  ⟨A.boundedBelow_quot h.1, A.boundedAbove_quot h.2⟩

end Subcomplex

lemma _root_.OAI.NumberTheory.Transcendence.AbSh.single.isLE (A : AbSh S) (n : ℤ) :
    (A.single n).IsLE n :=
  fun _ => Cx.single.isLE

lemma _root_.OAI.NumberTheory.Transcendence.AbSh.single.bounded (A : AbSh S) (n : ℤ) :
    (A.single n).Bounded :=
  ⟨AbSh.single.boundedBelow .., (AbSh.single.isLE A n).boundedAbove⟩

/-! ## Clever truncations -/

@[implicit_reducible]
def truncLE (X : CxSh S) (n : ℤ) : X.Subcomplex where
  stalk p := (X.stalk p).truncLE n
  isOpen i := by
    rcases lt_trichotomy i n with h | rfl | h
    · simp_rw [Cx.truncLE.obj_of_lt h]
      exact (X.sheets i).open_true
    · simp_rw [Cx.truncLE.obj_eq]
      exact X.cycles_open i
    · simp_rw [Cx.truncLE.obj_of_gt h]
      exact (AbSh.Hom.id (X.term i)).kernel_open

@[implicit_reducible]
def truncGEKer (X : CxSh S) (n : ℤ) : X.Subcomplex where
  stalk p := (X.stalk p).truncGEKer n
  isOpen i := by
    rcases lt_trichotomy i n with h | rfl | h
    · simp_rw [Cx.truncGEKer.obj_of_lt h]
      exact (X.sheets i).open_true
    · simp_rw [Cx.truncGEKer.obj_eq]
      exact X.boundaries_open i
    · simp_rw [Cx.truncGEKer.obj_of_gt h]
      exact (AbSh.Hom.id (X.term i)).kernel_open

abbrev truncGE (X : CxSh S) (n : ℤ) : CxSh S := (X.truncGEKer n).quot

namespace truncLE

lemma stalk (X : CxSh S) (n : ℤ) (p : S.pt) :
    X.truncLE n p = (X.stalk p).truncLE n := rfl

instance [X.Scalar K] : (X.truncLE n).Stable K :=
  ⟨fun p => (inferInstance : ((X.stalk p).truncLE n).Stable K)⟩

lemma mapsTo (f : X.Arrow Y) (n : ℤ) :
    f.MapsTo (X.truncLE n) (Y.truncLE n) :=
  fun p => Cx.truncLE.mapsTo (f.app p) n

lemma mapsTo' (f : X.Hom X') (n : ℤ) :
    f.MapsTo (X.truncLE n) (X'.truncLE n) :=
  mapsTo f.arrow n

lemma isLE : (X.truncLE n).cx.IsLE n :=
  fun _ => Cx.truncLE.isLE

lemma mono (h : i ≤ j) : X.truncLE i ≤ X.truncLE j :=
  fun _ => Cx.truncLE.mono h

lemma le {A : X.Subcomplex} (h : A.cx.IsLE n) : A ≤ X.truncLE n :=
  fun p => Cx.truncLE.le (h p)

def lift (f : X'.Hom X) (h : X'.IsLE n) : X'.Hom (X.truncLE n).cx :=
  (X.truncLE n).lift f (fun p _ => Cx.truncLE.of_isLE _ (h p))

@[implicit_reducible]
def liftArrow (f : Y.Arrow X) (h : Y.IsLE n) : Y.Arrow (X.truncLE n).cx :=
  (X.truncLE n).liftArrow f (fun p _ => Cx.truncLE.of_isLE _ (h (f.base p)))

lemma qisoLE : (X.truncLE n).ι.QisoLE n :=
  fun _ _ => Cx.truncLE.H_bijective

lemma qiso_iff : (X.truncLE n).ι.Qiso ↔ X.IsHLE n :=
  forall_congr' fun _ => Cx.truncLE.qiso_iff

lemma restrict_qiso (f : X.Arrow Y) (n : ℤ) :
    (f.restrict (mapsTo f n)).Qiso ↔ f.QisoLE n :=
  forall_congr' fun p => Cx.truncLE.restrict_qiso (f.app p) n

lemma restrict_qiso' (f : X.Hom X') (n : ℤ) :
    (f.restrict (mapsTo' f n)).Qiso ↔ f.QisoLE n :=
  restrict_qiso f.arrow n

def proj (X : CxSh S) (n : ℤ) :
    (X.truncLE n).cx.Hom ((X.H n).single n) where
  app p := Cx.truncLE.proj (X.stalk p) n
  map i := by
    intro U s hs
    by_cases h : i = n
    · subst i
      change (X.H n).sheets.Good (fun p x =>
        Cx.single.val ((Cx.truncLE.proj (X.stalk p) n).f n (s p x)))
      exact (X.good_cl n ((X.truncLE n).ι.map n hs)
        (fun p x => Cx.truncLE.cycle_val (X := X.stalk p) (s p x))).congr
          fun p x => (Cx.truncLE.val_proj (X := X.stalk p) (s p x)).symm
    · exact ((((X.H n).single n).sheets i).good_zero U).congr
        (fun _ _ => (Cx.single.subsingleton h).elim ..)

lemma proj_app (X : CxSh S) (n : ℤ) (p : S.pt) :
    (proj X n).app p = Cx.truncLE.proj (X.stalk p) n := rfl

@[simp] lemma linear_proj [X.Scalar K] : (proj X n).Linear K :=
  fun _ => Cx.truncLE.linear_proj

lemma naturality (f : X.Arrow Y) (n : ℤ) :
    ((f.H n).single n).comp (proj X n).arrow =
      (proj Y n).arrow.comp (f.restrict (mapsTo f n)) :=
  Arrow.ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm)
    (fun p => heq_of_eq (Cx.truncLE.naturality (f.app p) n))

lemma naturality' (f : X.Hom X') (n : ℤ) :
    ((f.H n).single n).comp (proj X n) =
      (proj X' n).comp (f.restrict (mapsTo' f n)) :=
  Hom.ext (fun p => Cx.truncLE.naturality (f.app p) n)

lemma inclusion_qisoLE (h : i ≤ j) :
    (Subcomplex.inclusion (mono (X := X) h)).QisoLE i :=
  fun _ _ => Cx.truncLE.inclusion_H_bijective h

end truncLE

namespace truncGEKer

lemma stalk (X : CxSh S) (n : ℤ) (p : S.pt) :
    X.truncGEKer n p = (X.stalk p).truncGEKer n := rfl

instance [X.Scalar K] : (X.truncGEKer n).Stable K :=
  ⟨fun p => (inferInstance : ((X.stalk p).truncGEKer n).Stable K)⟩

lemma mapsTo (f : X.Arrow Y) (n : ℤ) :
    f.MapsTo (X.truncGEKer n) (Y.truncGEKer n) :=
  fun p => Cx.truncGEKer.mapsTo (f.app p) n

lemma mapsTo' (f : X.Hom X') (n : ℤ) :
    f.MapsTo (X.truncGEKer n) (X'.truncGEKer n) :=
  mapsTo f.arrow n

lemma le : X.truncGEKer n ≤ X.truncLE n :=
  fun _ => Cx.truncGEKer.le

lemma isLE : (X.truncGEKer n).cx.IsLE n :=
  fun p _ hi => (Cx.Subcomplex.cx_zero_iff _).mpr
    (Cx.truncGEKer.obj_of_gt (X := X.stalk p) hi)

lemma isHLE (h : i+1 = n) : (X.truncGEKer n).cx.IsHLE i :=
  fun p j _ => Cx.truncGEKer.H_zero (X := X.stalk p) (by omega)

lemma of_lt (h : i < n) : X.truncLE i ≤ X.truncGEKer n :=
  fun _ => Cx.truncGEKer.of_lt h

lemma mono (h : i ≤ j) : X.truncGEKer i ≤ X.truncGEKer j :=
  fun _ => Cx.truncGEKer.mono h

lemma qiso_inclusion (h : i+1 = n) :
    (Subcomplex.inclusion (of_lt (X := X) (by omega : i < n))).Qiso :=
  fun _ => Cx.truncGEKer.qiso_inclusion h

end truncGEKer

lemma truncLE.shortExact (X : CxSh S) (n : ℤ) :
    ShortExact (Subcomplex.inclusion truncGEKer.le) (proj X n) :=
  fun p => Cx.truncLE.shortExact (X.stalk p) n

namespace truncGE

lemma isGE : (X.truncGE n).IsGE n :=
  fun _ => Cx.truncGE.isGE

def desc (f : X.Hom X') (h : X'.IsGE n) : (X.truncGE n).Hom X' :=
  (X.truncGEKer n).desc f (fun p _ _ => Cx.truncGEKer.of_isGE _ (h p))

@[implicit_reducible]
def descArrow (f : X.Arrow Y) (h : Y.IsGE n) : (X.truncGE n).Arrow Y :=
  (X.truncGEKer n).descArrow f (fun p _ _ => Cx.truncGEKer.of_isGE _ (h p))

lemma qiso_iff : (X.truncGEKer n).π.Qiso ↔ X.IsHGE n :=
  forall_congr' fun _ => Cx.truncGE.qiso_iff

lemma mapQuot_qiso (f : X.Arrow Y) (n : ℤ) :
    (f.mapQuot (truncGEKer.mapsTo f n)).Qiso ↔
      ∀ p i, n ≤ i → Bijective ((f.app p).H i) :=
  forall_congr' fun p => Cx.truncGE.mapQuot_qiso (f.app p) n

lemma mapQuot_qiso' (f : X.Hom X') (n : ℤ) :
    (f.mapQuot (truncGEKer.mapsTo' f n)).Qiso ↔
      ∀ p i, n ≤ i → Bijective ((f.app p).H i) :=
  mapQuot_qiso f.arrow n

def incl (X : CxSh S) (n : ℤ) :
    ((X.H n).single n).Hom (X.truncGE n) where
  app p := Cx.truncGE.incl (X.stalk p) n
  map i := ((truncLE.proj X n).map i).of_surjective
    (fun p => (truncLE.shortExact X n p).surj i)
    (fun _ s hs => (((X.truncGEKer n).π.comp (X.truncLE n).ι).map i hs).congr fun p x =>
      congrArg (fun f => Cx.Hom.f f i (s p x)) (Cx.truncGE.diamond (X := X.stalk p) n).symm)

lemma incl_app (X : CxSh S) (n : ℤ) (p : S.pt) :
    (incl X n).app p = Cx.truncGE.incl (X.stalk p) n := rfl

@[simp] lemma linear_incl [X.Scalar K] : (incl X n).Linear K :=
  fun _ => Cx.truncGE.linear_incl

lemma naturality (f : X.Arrow Y) (n : ℤ) :
    (f.mapQuot (truncGEKer.mapsTo f n)).comp (incl X n).arrow =
      (incl Y n).arrow.comp ((f.H n).single n) :=
  Arrow.ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm)
    (fun p => heq_of_eq (Cx.truncGE.naturality (f.app p) n))

lemma naturality' (f : X.Hom X') (n : ℤ) :
    (f.mapQuot (truncGEKer.mapsTo' f n)).comp (incl X n) =
      (incl X' n).comp ((f.H n).single n) :=
  Hom.ext (fun p => Cx.truncGE.naturality (f.app p) n)

lemma diamond (n : ℤ) :
    (incl X n).comp (truncLE.proj X n) =
      (X.truncGEKer n).π.comp (X.truncLE n).ι :=
  Hom.ext fun _ => Cx.truncGE.diamond n

end truncGE

/-! ## Stupid truncations -/

@[implicit_reducible]
def cut (X : CxSh S) (n : ℤ) : X.Subcomplex where
  stalk p := (X.stalk p).cut n
  isOpen i := (X.term i).open_supported _

namespace cut

lemma stalk (X : CxSh S) (n : ℤ) (p : S.pt) :
    X.cut n p = (X.stalk p).cut n := rfl

instance [X.Scalar K] : (X.cut n).Stable K :=
  ⟨fun p => (inferInstance : ((X.stalk p).cut n).Stable K)⟩

lemma mapsTo (f : X.Arrow Y) (n : ℤ) :
    f.MapsTo (X.cut n) (Y.cut n) :=
  fun p => Cx.cut.mapsTo (f.app p) n

lemma mapsTo' (f : X.Hom X') (n : ℤ) :
    f.MapsTo (X.cut n) (X'.cut n) :=
  mapsTo f.arrow n

lemma isGE : (X.cut n).cx.IsGE n :=
  fun _ => Cx.cut.isGE

lemma quot_isLE : (X.cut n).quot.IsLE (n-1) :=
  fun _ => Cx.cut.quot_isLE

lemma antitone (h : i ≤ j) : X.cut j ≤ X.cut i :=
  fun _ => Cx.cut.antitone h

lemma π_qisoLE (h : i+1 < n) : (X.cut n).π.QisoLE i :=
  fun _ j _ => Cx.cut.π_H_bijective (by omega)

def proj (X : CxSh S) (n : ℤ) :
    (X.cut n).cx.Hom ((X.term n).single n) :=
  ((X.cut n).ι.term n).liftSingle
    (fun p x hx => by rw [((isGE p).bdry_iff x).mp hx, map_zero])

lemma proj_app (X : CxSh S) (n : ℤ) (p : S.pt) :
    (proj X n).app p = Cx.cut.proj (X.stalk p) n := rfl

@[simp] lemma linear_proj [X.Scalar K] : (proj X n).Linear K :=
  fun _ => Cx.cut.linear_proj

lemma naturality (f : X.Arrow Y) (n : ℤ) :
    ((f.term n).single n).comp (proj X n).arrow =
      (proj Y n).arrow.comp (f.restrict (mapsTo f n)) :=
  Arrow.ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm)
    (fun p => heq_of_eq (Cx.cut.naturality (f.app p) n))

lemma naturality' (f : X.Hom X') (n : ℤ) :
    ((f.term n).single n).comp (proj X n) =
      (proj X' n).comp (f.restrict (mapsTo' f n)) :=
  Hom.ext (fun p => Cx.cut.naturality (f.app p) n)

lemma shortExact (X : CxSh S) (h : i+1 = j) :
    ShortExact (Subcomplex.inclusion (antitone (by omega : i ≤ j))) (proj X i) :=
  fun p => Cx.cut.shortExact (X.stalk p) h

lemma ι_bijective (h : X.IsGE n) (p : S.pt) (j : ℤ) :
    Bijective (((X.cut n).ι.app p).f j) := by
  rcases lt_or_ge j n with hj | hj
  · exact Cx.bijective_of_subsingletons _ (isGE p j hj) (h p j hj)
  · exact Cx.cut.val_bijective hj

lemma ι_qiso (h : X.IsGE n) : (X.cut n).ι.Qiso :=
  fun p => Cx.Hom.qiso_of_bijective _ (ι_bijective h p)

lemma zero_of_lt (h : X.IsLE i) (e : i < n) (p : S.pt) (j : ℤ) :
    Subsingleton ((((X.cut n).cx).stalk p).E j) := by
  rcases lt_or_ge j n with hj | hj
  · exact isGE p j hj
  · exact (X.cut n).isLE_cx h p j (e.trans_le hj)

end cut

lemma truncLE.acyclic_of_lt (h : X.IsHGE j) (e : i < j) (p : S.pt) :
    ((X.truncLE i).cx.stalk p).Acyclic := by
  intro k
  rcases le_or_gt k i with hk | hk
  · exact ⟨fun _ _ => (qisoLE p k hk).1 ((h p k (hk.trans_lt e)).elim ..)⟩
  · exact isLE.H p k hk

/-- Naturality including on both short exact sequences above. -/
lemma Arrow.restrict_inclusion (f : X.Arrow Y)
    {A A' : X.Subcomplex} {B B' : Y.Subcomplex}
    (a : A ≤ A') (b : B ≤ B') (h : f.MapsTo A B) (h' : f.MapsTo A' B') :
    (f.restrict h').comp (Subcomplex.inclusion a).arrow =
      (Subcomplex.inclusion b).arrow.comp (f.restrict h) :=
  ext ((Geom.id_comp f.base).trans (Geom.comp_id _).symm)
    (fun _ => .refl _)

end CxSh
end OAI.NumberTheory.Transcendence
