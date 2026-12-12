module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar

/-!
# Test representations

Data format for the finite list of tests identifying the conjugacy class
of a cocharacter in the tame argument. For a given group G and cocharacter μ,
a test is:
* a finite-dimensional representation, given by polynomial functions
  in the ambient matrix entries (including the inverse);
* together with a weighted basis describing how μ acts.

`Signature.Separates` asks that a collection of tests suffices to identify μ up to
conjugation, from among all cocharacters with the given weights.

Our polynomial format here is an array of coefficients paired with
ordered words in the entries and a padding variable. Thus we work with
a static degree bound and can readily substitute, homogenize, and
quantify using only finite-index vectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Matrix Groups

abbrev Letter (n : Type) := Option (Bool × n × n)
abbrev Word (n : Type) (d : ℕ) := Fin d → Letter n

abbrev Test (n m : Type) [DecidableEq m] [Fintype m] (d : ℕ)
    (R : Type) [CommRing R] :=
  (Word n d → Matrix m m R) × GL m R

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] {d : ℕ}
variable {R S : Type} [CommRing R] [CommRing S]

def letters (x : GL n R) (i : Letter n) : R :=
  i.elim 1 (glEntries x)

namespace Test
variable (r : Test n m d R)

def eval (x : GL n R) : Matrix m m R :=
  .of fun i j => ∑ a : Word n d, r.1 a i j * (∏ h, letters x (a h))

theorem scaled_eval (x : GL n R) (s : R) (i j) :
    s ^ d * r.eval x i j =
      ∑ a : Word n d, r.1 a i j * (∏ h, (s * letters x (a h))) := by
  simp only [eval, of_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

def map (f : R →+* S) (r : Test n m d R) : Test n m d S :=
  (fun a => (r.1 a).map f, GeneralLinearGroup.map f r.2)

theorem eval_map (x : GL n R) (f : R →+* S) :
    (r.eval x).map f = (r.map f).eval (GeneralLinearGroup.map f x) := by
  have e (i : Letter n) : f (letters x i) = letters (GeneralLinearGroup.map f x) i := by
    rcases i with _|⟨b, i, j⟩
    · exact map_one f
    · cases b <;> rfl
  ext i j
  simp [eval, map, e]

variable (w : m → ℤ)

/-- The test passes a given cocharacter: there is a weight basis of the required type. -/
def Passes (ν : Cochar n R) : Prop :=
  ∃ B : GL m R, ∀ t : Rˣ, r.eval (ν.hom t) = (Cochar.hom (w, B) t).val

structure Valid (G : Model n) (μ : Cochar n R) : Prop where
  group : G.IsGroup R
  mem (t) : μ.hom t ∈ G.pts R
  one : r.eval 1 = 1
  mul ⦃x y⦄ : x ∈ G.pts R → y ∈ G.pts R → r.eval (x * y) = r.eval x * r.eval y
  weights (t) : r.eval (μ.hom t) = (Cochar.hom (w, r.2) t).val

namespace Valid
variable {r w} {G : Model n} {μ : Cochar n R}
variable (h : r.Valid w G μ) {x : GL n R}

def gl (h : r.Valid w G μ) (hx : x ∈ G.pts R) : GL m R where
  val := r.eval x
  inv := r.eval x⁻¹
  val_inv := by rw [← h.mul hx (h.group.inv_mem hx), mul_inv_cancel, h.one]
  inv_val := by rw [← h.mul (h.group.inv_mem hx) hx, inv_mul_cancel, h.one]

theorem gl_val (hx : x ∈ G.pts R) : (h.gl hx).val = r.eval x := rfl

theorem gl_mul {y} (hx : x ∈ G.pts R) (hy : y ∈ G.pts R) :
    h.gl (h.group.mul_mem hx hy) = h.gl hx * h.gl hy := Units.ext (h.mul hx hy)

theorem gl_inv (hx : x ∈ G.pts R) :
    h.gl (h.group.inv_mem hx) = (h.gl hx)⁻¹ := Units.ext rfl

def hom (h : r.Valid w G μ) : G.group R →* GL m R where
  toFun y := h.gl (h.group.mem.mp y.prop)
  map_one' := Units.ext h.one
  map_mul' _ _ := h.gl_mul _ _

theorem pow (hx : x ∈ G.pts R) (a : ℕ) : r.eval (x ^ a) = (h.gl hx ^ a).val :=
  by
    let y : G.group R := ⟨x, h.group.mem.mpr hx⟩
    have coe (z : G.group R) : h.hom z = h.gl (h.group.mem.mp z.prop) := rfl
    have e := map_pow h.hom y a
    rw [coe, coe] at e
    have ex : (y ^ a).val = x ^ a := Subgroup.coe_pow _ y a
    rw [← ex, ← h.gl_val (h.group.mem.mp (y ^ a).prop), e]

theorem of_injective (f : R →+* S) (hi : Function.Injective f)
    (hf : (r.map f).Valid w G (μ.map f)) :
    r.Valid w G μ where
  group := hf.group.of_injective f hi
  mem t := by
    rw [← G.map_mem_iff f hi, Cochar.map_hom]
    exact hf.mem _
  one := Matrix.map_injective hi (by
    beta_reduce
    rw [eval_map, map_one, hf.one, Matrix.map_one _ f.map_zero f.map_one])
  mul x y hx hy := Matrix.map_injective hi (by
    beta_reduce
    rw [Matrix.map_mul, eval_map, eval_map, eval_map, map_mul]
    exact hf.mul (G.map_mem _ hx) (G.map_mem _ hy))
  weights t := Matrix.map_injective hi (by
    beta_reduce
    change _ = (GeneralLinearGroup.map f _).val
    rw [eval_map, Cochar.map_hom, Cochar.map_hom]
    exact hf.weights _)

end Valid

/-- The tautological test (the original representation). -/
def base (μ : Cochar n R) : Test n n 1 R :=
  (fun a => .of fun i j =>
    if a = (fun _ => some (false, i, j)) then 1 else 0, μ.2)

theorem base_eval (μ : Cochar n R) (x : GL n R) : (base μ).eval x = x.val := by
  ext i j
  simp [base, eval]
  rfl

theorem base_valid (μ : Cochar n R) {G : Model n} (hg : G.IsGroup R)
    (hm : ∀ t, μ.hom t ∈ G.pts R) :
    (base μ).Valid μ.1 G μ where
  group := hg
  mem := hm
  one := by rw [base_eval];rfl
  mul _ _ _ _ := by simp [base_eval]
  weights t := base_eval μ _

theorem base_map (f : R →+* S) (μ : Cochar n R) :
    (base μ).map f = base (μ.map f) := by
  refine Prod.ext ?_ rfl
  ext a i j
  simp [base, map]

end Test

/-- A list of tests: its static shape. -/
structure Signature where
  count : ℕ
  dim : Fin count → ℕ
  degree : Fin count → ℕ
  weights : (i : Fin count) → Fin (dim i) → ℤ

namespace Signature

variable (s : Signature)

abbrev Family (n : Type) (R : Type) [CommRing R] :=
  (i : Fin s.count) → Test n (Fin (s.dim i)) (s.degree i) R

/-- The tests suffice to identify μ. -/
structure Separates (r : s.Family n R) (G : Model n) (μ : Cochar n R) : Prop where
  group : G.IsGroup R
  mem (t) : μ.hom t ∈ G.pts R
  valid (i) : (r i).Valid (s.weights i) G μ
  detects (B : GL n R) :
    (∀ t, Cochar.hom (μ.1, B) t ∈ G.pts R) →
    (∀ i, (r i).Passes (s.weights i) (μ.1, B)) →
    ∃ g ∈ G.pts R, (μ.conj g).hom = Cochar.hom (μ.1, B)

end Signature

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
