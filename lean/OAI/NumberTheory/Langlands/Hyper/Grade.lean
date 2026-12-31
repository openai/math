module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Field.Defs

/-!
# Gradings via torus actions

A convenient linear interface for ℤ-gradings over a field of characteristic zero.
Specify an operator `scale t` for each scalar unit, such that simultaneous weight vectors
span. Projection operators are derived in `Grade.Projection`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Hyper

variable {k : Type} [Field k] {V W : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The weight relation before bundling. -/
def Weight (s : kˣ → V →ₗ[k] V) (i : ℤ) (x : V) : Prop :=
  ∀ t, s t x = (t : k) ^ i • x

namespace Weight

variable {s : kˣ → V →ₗ[k] V} {i : ℤ} {x y : V}

lemma zero : Weight s i 0 := fun _ => by simp

lemma add (hx : Weight s i x) (hy : Weight s i y) : Weight s i (x + y) :=
  fun t => by rw [map_add, hx t, hy t, smul_add]

lemma smul (hx : Weight s i x) (r : k) : Weight s i (r • x) :=
  fun t => by rw [map_smul, hx t, smul_comm]

end Weight

/-- Every vector is a finite sum of homogeneous vectors. -/
def Spanning (s : kˣ → V →ₗ[k] V) : Prop :=
  ∀ (P : V → Prop), (∀ i x, Weight s i x → P x) →
    (∀ x y, P x → P y → P (x + y)) → ∀ x, P x

/-- ℤ-grading on a vector space. -/
structure Grade (k : Type) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  scale : kˣ → V →ₗ[k] V
  spanning : Spanning scale

namespace Grade

variable (g : Grade k V) {x y : V} {i : ℤ}

/-- `g.Homog i x` when `x` has degree `i`. -/
def Homog := Weight g.scale

@[simp] lemma homog_zero (i : ℤ) : g.Homog i 0 := Weight.zero

lemma Homog.add {g : Grade k V} (hx : g.Homog i x) (hy : g.Homog i y) :
    g.Homog i (x + y) := Weight.add hx hy

lemma Homog.smul {g : Grade k V} (hx : g.Homog i x) (r : k) :
    g.Homog i (r • x) := Weight.smul hx r

@[elab_as_elim]
lemma induction {P : V → Prop} (x : V) (homog : ∀ i y, g.Homog i y → P y)
    (add : ∀ y z, P y → P z → P (y + z)) : P x := g.spanning P homog add x

@[simp] lemma scale_one : g.scale 1 = .id := by
  ext x
  induction x using g.induction with
  | homog i x hx => simp [hx 1]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

lemma scale_mul (t u : kˣ) (x : V) : g.scale (t * u) x = g.scale t (g.scale u x) := by
  induction x using g.induction with
  | homog i x hx =>
    rw [hx, hx, map_smul, hx, Units.val_mul, mul_zpow, mul_smul, smul_comm]
  | add _ _ hx hy => simp only [map_add, hx, hy]

def piece (i : ℤ) : Submodule k V where
  carrier := {x | g.Homog i x}
  add_mem' := Weight.add
  zero_mem' := Weight.zero
  smul_mem' r _ h := Weight.smul h r

lemma mem_piece : x ∈ g.piece i ↔ g.Homog i x := Iff.rfl

variable (h : Grade k W)

/-- A homogeneous linear map of degree `m`. -/
def Degree (m : ℤ) (f : V →ₗ[k] W) : Prop :=
  ∀ t x, h.scale t (f x) = (t : k) ^ m • f (g.scale t x)

variable {g h} {f f' : V →ₗ[k] W} {m : ℤ}

lemma Degree.homog (hf : g.Degree h m f) (hx : g.Homog i x) : h.Homog (i+m) (f x) :=
  fun t => by rw [hf, hx, map_smul, zpow_add₀ t.ne_zero, mul_smul, smul_comm]

lemma degree_of_homog (hf : ∀ i x, g.Homog i x → h.Homog (i+m) (f x)) : g.Degree h m f := by
  intro t x
  induction x using g.induction with
  | homog i x hx =>
    rw [hf _ _ hx, hx, map_smul, zpow_add₀ t.ne_zero, mul_smul, smul_comm]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

lemma degree_zero_iff : g.Degree h 0 f ↔ ∀ t x, h.scale t (f x) = f (g.scale t x) := by
  simp [Degree]

lemma Degree.eq (hf : g.Degree h 0 f) (t : kˣ) (x : V) :
    h.scale t (f x) = f (g.scale t x) := degree_zero_iff.mp hf t x

lemma Degree.pres (hf : g.Degree h 0 f) (hx : g.Homog i x) : h.Homog i (f x) := by
  simpa only [add_zero] using hf.homog hx

lemma degree_id : g.Degree g 0 .id := degree_zero_iff.mpr fun _ _ => rfl

lemma degree_zero : g.Degree h m 0 := fun _ _ => by simp

lemma Degree.add (hf : g.Degree h m f) (hf' : g.Degree h m f') : g.Degree h m (f + f') :=
  fun _ _ => by rw [LinearMap.add_apply, map_add, hf, hf', LinearMap.add_apply, smul_add]

lemma Degree.smul (hf : g.Degree h m f) (r : k) : g.Degree h m (r • f) :=
  fun _ _ => by rw [LinearMap.smul_apply, map_smul, hf, LinearMap.smul_apply, smul_comm]

lemma Degree.comp {X : Type*} [AddCommGroup X] [Module k X] {l : Grade k X}
    {z : X →ₗ[k] V} {n : ℤ} (hf : g.Degree h m f) (hz : l.Degree g n z) :
    l.Degree h (m+n) (f ∘ₗ z) :=
  fun t x => by
    rw [LinearMap.comp_apply, hf, hz, map_smul, zpow_add₀ t.ne_zero, mul_smul,
      LinearMap.comp_apply]

/-- Concentrated in one degree. -/
def pure (k : Type) [Field k] (V : Type*) [AddCommGroup V] [Module k V] (i : ℤ) : Grade k V where
  scale t := (t : k) ^ i • LinearMap.id
  spanning _ homog _ x := homog i x (fun _ => rfl)

lemma homog_pure : (Grade.pure k V i).Homog i x := fun _ => rfl

lemma pure_scale (i : ℤ) (t : kˣ) (x : V) :
    (Grade.pure k V i).scale t x = (t : k) ^ i • x := rfl

@[simp] lemma pure_zero_scale (t : kˣ) : (Grade.pure k V 0).scale t = .id := by
  ext; simp [pure_scale]

end Grade

end OAI.NumberTheory.Langlands.Hyper
