module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Bracket
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Transport

A right [G]-torsor with a chosen frame on each test can be expressed by transport,
i.e. contravariant functorial transitions reading the pulled frame in the source frame.
Canonical torsors (universal, bundles from representations) have such frames on the
presentation sites we use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

/-- Transport law of a framed right [G]-torsor. -/
structure TransLaw (D : Display k) (G : Type) [Group G] [TopologicalSpace G] where
  trans {X Y : D.Test} : (X ⟶ Y) → C(X.base.space, G)
  trans_id (X : D.Test) (x) : trans (𝟙 X) x = 1
  trans_comp {X Y Z : D.Test} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    trans (f ≫ g) x = trans f x * trans g (locMap f x)

attribute [simp] TransLaw.trans_id TransLaw.trans_comp

/-- A continuous left action. Use bundled actions rather than typeclass instances
to allow different actions on the same target. -/
structure ActOn (G M : Type) [Group G] [TopologicalSpace G] [TopologicalSpace M] where
  ap : G → M → M
  ap_one (m) : ap 1 m = m
  ap_mul (g h m) : ap (g * h) m = ap g (ap h m)
  continuous : Continuous (fun p : G × M => ap p.1 p.2)

attribute [simp] ActOn.ap_one ActOn.ap_mul

variable {G : Type} [Group G] [TopologicalSpace G]
variable {H : Type} [Group H] [TopologicalSpace H] {M : Type} [TopologicalSpace M]

namespace ActOn

/-- Restrict along a homomorphism. -/
@[simps]
def pull (A : ActOn G M) (φ : H →ₜ* G) : ActOn H M where
  ap g := A.ap (φ g)
  ap_one m := by simp
  ap_mul _ _ _ := by simp
  continuous := A.continuous.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Trivial action. -/
@[simps]
def trivial (G M : Type) [Group G] [TopologicalSpace G] [TopologicalSpace M] :
    ActOn G M where
  ap _ m := m
  ap_one _ := rfl
  ap_mul _ _ _ := rfl
  continuous := continuous_snd

/-- Left multiplication. -/
@[simps]
def left (G : Type) [Group G] [TopologicalSpace G] [ContinuousMul G] :
    ActOn G G where
  ap := (· * ·)
  ap_one := one_mul
  ap_mul := mul_assoc
  continuous := continuous_mul

@[simp] theorem inv_ap_ap (A : ActOn G M) (g m) : A.ap g⁻¹ (A.ap g m) = m := by
  rw [← A.ap_mul, inv_mul_cancel, A.ap_one]

@[simp] theorem ap_inv_ap (A : ActOn G M) (g m) : A.ap g (A.ap g⁻¹ m) = m := by
  rw [← A.ap_mul, mul_inv_cancel, A.ap_one]

end ActOn

namespace TransLaw

/-- Trivial transport. -/
def trivial (D : Display k) (G : Type) [Group G] [TopologicalSpace G] : TransLaw D G where
  trans _ := .const _ 1
  trans_id _ _ := rfl
  trans_comp _ _ _ := (one_mul _).symm

@[simp] theorem trivial_trans (f : X ⟶ Y) (x) : (trivial D G).trans f x = 1 := rfl


/-- Apply a homomorphism. -/
def push (T : TransLaw D G) (φ : G →ₜ* H) : TransLaw D H where
  trans f := ⟨fun x => φ (T.trans f x), φ.continuous.comp (T.trans f).continuous⟩
  trans_id _ _ := by simp
  trans_comp _ _ _ := by simp

@[simp] theorem push_trans (T : TransLaw D G) (φ : G →ₜ* H) (f : X ⟶ Y) (x) :
    (T.push φ).trans f x = φ (T.trans f x) := rfl

/-- Pullback to another display. -/
def pull (T : TransLaw E G) (F : DisplayMap D E) : TransLaw D G where
  trans f := T.trans (F.map f)
  trans_id _ _ := by rw [F.map_id, T.trans_id]
  trans_comp f g x := by
    rw [F.map_comp, T.trans_comp, locMap_map]

@[simp] theorem pull_trans (T : TransLaw E G) (F : DisplayMap D E) (f : X ⟶ Y) :
    (T.pull F).trans f = T.trans (F.map f) := rfl

variable (T : TransLaw D G)

/-- Restriction in the associated [M]-bundle of spaces. -/
def twist (A : ActOn G M) (f : X ⟶ Y) (m : C(Y.base.space, M)) :
    C(X.base.space, M) :=
  ⟨fun x => A.ap (T.trans f x) (m (locMap f x)),
   A.continuous.comp ((T.trans f).continuous.prodMk (m.continuous.comp (locMap f).continuous))⟩

@[simp] theorem twist_apply (A : ActOn G M) (f : X ⟶ Y) (m) (x) :
    T.twist A f m x = A.ap (T.trans f x) (m (locMap f x)) := rfl


/-- Associated bundle of spaces (underlying presheaf). -/
def assoc (A : ActOn G M) : D.Psh where
  obj X := ULift C(X.unop.base.space, M)
  map f := ↾fun m => ⟨T.twist A f.unop m.down⟩
  map_id _ := by
    ext
    simp
  map_comp _ _ := by
    ext
    simp

/-- A global section of the associated bundle of spaces. -/
@[ext]
structure Section (A : ActOn G M) where
  val (X : D.Test) : C(X.base.space, M)
  natural {X Y : D.Test} (f : X ⟶ Y) (x) :
    A.ap (T.trans f x) (val Y (locMap f x)) = val X x

/-- A morphism of transports, i.e. forward map of framed torsors, sending the source frame
to the target frame times `val`. -/
@[ext]
structure Hom (U : TransLaw D G) where
  val (X : D.Test) : C(X.base.space, G)
  natural {X Y : D.Test} (f : X ⟶ Y) (x) :
    val X x * T.trans f x = U.trans f x * val Y (locMap f x)

end TransLaw

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
