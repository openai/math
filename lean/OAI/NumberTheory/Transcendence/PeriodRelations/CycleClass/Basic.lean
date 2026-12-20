module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Kahler.CupOp

/-!
# Common data for applications of cycle classes

This file is deliberately a very loose structure to enable sharing
foundational constructions and lemmas across the cohomologies. Coherent
laws can be restricted to relevant objects (e.g. smooth, or smooth
projective). The data are always defined on all separated finite type
schemes over the given base ring, with junk values allowed off the relevant
objects. The coefficients also need not be a field.

Tate twists are handled via a choice of frame (e.g. for ℓ-adic cohomology
over an algebraically closed field, a compatible system of primitive
roots). This is reflected in `C1`: the first Chern class then has target H².
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

/-- Graded cohomology groups, with cup and pullbacks. We don't require any
functoriality at this level (we may only have it for relevant objects).
See `Coh.Law`. -/
structure Coh (k R : Type) [CommRing k] [CommRing R] where
  g (X : SchFT k) (i : ℤ) : Type u
  [group (X : SchFT k) (i : ℤ) : AddCommGroup (g X i)]
  [scalar (X : SchFT k) (i : ℤ) : Module R (g X i)]
  one (X : SchFT k) : g X 0
  cup (X : SchFT k) {i j n : ℤ} (h : i+j=n) : g X i →ₗ[R] g X j →ₗ[R] g X n
  one_cup (X : SchFT k) {i : ℤ} (x : g X i) :
    cup X (zero_add i) (one X) x = x
  assoc (X : SchFT k) {i j l s t n : ℤ} (h : i+j=s) (h' : j+l=t) (e : s+l=n)
      (x : g X i) (y : g X j) (z : g X l) :
    cup X e (cup X h x y) z = cup X (by omega) x (cup X h' y z)
  comm (X : SchFT k) {i j n : ℤ} (h : i+j=n) (x : g X i) (y : g X j) :
    cup X h x y = ((i*j).negOnePow : ℤ) • cup X (by omega) y x
  pull {X Y : SchFT k} (f : X ⟶ Y) (i : ℤ) : g Y i →ₗ[R] g X i

namespace Coh

attribute [instance] group scalar
attribute [simp] one_cup

variable {k R : Type} [CommRing k] [CommRing R]
variable (H : Coh.{u} k R)

structure Law (good : SchFT k → Prop) : Prop where
  pull_id {X} (hx : good X) (i : ℤ) :
    H.pull (𝟙 X) i = LinearMap.id
  pull_comp {X Y Z} (hx : good X) (hy : good Y) (hz : good Z)
      (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℤ) :
    H.pull (f ≫ g) i = H.pull f i ∘ₗ H.pull g i
  pull_one {X Y} (hx : good X) (hy : good Y) (f : X ⟶ Y) :
    H.pull f 0 (H.one Y) = H.one X
  pull_cup {X Y} (hx : good X) (hy : good Y) (f : X ⟶ Y)
      {i j n : ℤ} (h : i+j=n) (x : H.g Y i) (y : H.g Y j) :
    H.pull f n (H.cup Y h x y) = H.cup X h (H.pull f i x) (H.pull f j y)

/-- Type of a first Chern class operator. -/
abbrev C1 := ∀ X, X.X.Line → H.g X 2

structure C1Law (c : H.C1) (good : SchFT k → Prop) : Prop where
  iso {X} (hx : good X) {L M : X.X.Line} (e : L.Isomorphic M) :
    c X L = c X M
  mul {X} (hx : good X) (L M : X.X.Line) :
    c X (L*M) = c X L + c X M
  pull {X Y} (hx : good X) (hy : good Y) (f : X ⟶ Y) (L : Y.X.Line) :
    H.pull f 2 (c Y L) = c X (f.hom.lineMap L)

def cupOp (X : SchFT k) : CupOp R (H.g X) := ⟨H.cup X⟩

/-- Homogeneous power. -/
def pow (X : SchFT k) {i : ℤ} (x : H.g X i) (n : ℕ) {j : ℤ} (h : n*i=j) : H.g X j :=
  (H.cupOp X).powMul x n (by omega) (H.one X)

@[simp] lemma cupOp_cup (X : SchFT k) {i j n : ℤ} (h : i+j=n) :
    (H.cupOp X).cup h = H.cup X h :=
  rfl

lemma comm_even (X : SchFT k) {i j n : ℤ} (hi : Even i) (h : i+j=n)
    (x : H.g X i) (y : H.g X j) :
    H.cup X h x y = H.cup X (by omega) y x := by
  rw [H.comm, Int.negOnePow_even _ (hi.mul_right j), Units.val_one, one_smul]

@[simp] lemma cup_one (X : SchFT k) {i : ℤ} (x : H.g X i) :
    H.cup X (add_zero i) x (H.one X) = x :=
  (H.comm_even X Even.zero (zero_add i) _ _).symm.trans (H.one_cup X x)

@[simp] lemma pow_zero (X : SchFT k) {i : ℤ} (x : H.g X i) (h : (0:ℕ)*i=0) :
    H.pow X x 0 h = H.one X :=
  CupOp.powMul_zero ..

@[simp] lemma pow_one (X : SchFT k) {i : ℤ} (x : H.g X i) (h : (1:ℕ)*i=i) :
    H.pow X x 1 h = x := by
  simp [pow]

lemma pow_succ (X : SchFT k) {i : ℤ} (x : H.g X i) (n : ℕ) {j m : ℤ}
    (h : (n+1:ℕ)*i=j) (h' : n*i=m) :
    H.pow X x (n+1) h = H.cup X (by rw [← h, ← h']; push_cast; ring) x (H.pow X x n h') :=
  (H.cupOp X).powMul_succ x n _ (by simpa using h') _

variable {H} {good : SchFT k → Prop} {X Y : SchFT k}

lemma Law.maps (hl : H.Law good) (hx : good X) (hy : good Y) (f : X ⟶ Y) :
    (H.cupOp Y).Maps (H.cupOp X) (fun i => H.pull f i) := by
  intro i j n h x y
  exact hl.pull_cup hx hy f h x y

lemma Law.pull_pow (hl : H.Law good) (hx : good X) (hy : good Y) (f : X ⟶ Y)
    {i : ℤ} (x : H.g Y i) (n : ℕ) {j : ℤ} (h : n*i=j) :
    H.pull f j (H.pow Y x n h) = H.pow X (H.pull f i x) n h := by
  unfold pow
  rw [(hl.maps hx hy f).powMul, hl.pull_one hx hy]

end Coh
end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
