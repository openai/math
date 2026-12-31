module

public import OAI.NumberTheory.Langlands.Probe.Line.Poly

/-!
# Homogeneous sections and degree transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory Line

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
variable {d : ι → ℕ} {x y z : Line G d} {a b u v : ι → G}

/-- Homogeneous of a specified degree: induces maps between lines. -/
def HasDeg (p : Code G d) (u : ι → G) : Prop :=
  ∀ (x y : Line G d), y.level - x.level = u → ∃ f : x ⟶ y, poly f = p

namespace HasDeg

variable {p q : Code G d}

theorem zero (u : ι → G) : HasDeg (0 : Code G d) u :=
  fun _ _ _ => ⟨0, map_zero _⟩

theorem add (hp : HasDeg p u) (hq : HasDeg q u) : HasDeg (p + q) u := by
  intro x y e
  obtain ⟨f, hf⟩ := hp x y e
  obtain ⟨g, hg⟩ := hq x y e
  exact ⟨f + g, by rw [map_add, hf, hg]⟩

theorem smul (r : ℚ) (hp : HasDeg p u) : HasDeg (r • p) u := by
  intro x y e
  obtain ⟨f, hf⟩ := hp x y e
  exact ⟨r • f, by rw [map_smul, hf]⟩

theorem mul (hp : HasDeg p u) (hq : HasDeg q v) : HasDeg (p * q) (u + v) := by
  intro x z e
  obtain ⟨f, hf⟩ := hp x (bundle d (u + x.level)) (by simp)
  obtain ⟨g, hg⟩ := hq (bundle d (u + x.level)) z (by rw [level_bundle, add_comm u, ← sub_sub, e]; simp)
  exact ⟨f ≫ g, by rw [poly_comp, hf, hg]⟩

theorem single (m : Monom d a b) :
    HasDeg (.single m.pow 1 : Code G d) (b - a) := by
  intro x y e
  let n : Monom d x.level y.level :=
    ⟨m.pow, m.nonneg, fun i => (m.degree i).trans (congrFun e.symm i)⟩
  exact ⟨n.edge, poly_edge n⟩

theorem one : HasDeg (1 : Code G d) 0 := by simpa using! single (Monom.id d (0 : ι → G))

end HasDeg

theorem poly_hasDeg (f : x ⟶ y) : HasDeg (poly f) (y.level - x.level) := by
  induction f using QFree.induction with
  | zero => rw [map_zero]; exact .zero _
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'
  | smul _ _ ih => rw [map_smul]; exact ih.smul _
  | gen m =>
    change Monom d x.level y.level at m
    change HasDeg (poly m.edge) _
    rw [poly_edge]
    exact .single m

/-- The commutative monoid of homogeneous sections, recording their multidegree. -/
@[ext]
structure Sect (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (d : ι → ℕ) where
  deg : ι → G
  code : Code G d
  valid : HasDeg code deg

namespace Sect

instance : One (Sect G d) := ⟨⟨0, 1, .one⟩⟩
instance : Mul (Sect G d) := ⟨fun s t => ⟨_, _, s.valid.mul t.valid⟩⟩

variable (s t : Sect G d)

@[simp] theorem deg_one : (1 : Sect G d).deg = 0 := rfl
@[simp] theorem deg_mul : (s * t).deg = s.deg + t.deg := rfl
@[simp] theorem code_one : (1 : Sect G d).code = 1 := rfl
@[simp] theorem code_mul : (s * t).code = s.code * t.code := rfl

instance : CommMonoid (Sect G d) where
  mul_assoc _ _ _ := Sect.ext (by simp [add_assoc]) (by simp [mul_assoc])
  one_mul _ := Sect.ext (by simp) (by simp)
  mul_one _ := Sect.ext (by simp) (by simp)
  mul_comm s t := Sect.ext (add_comm s.deg t.deg) (mul_comm s.code t.code)

@[simp] theorem deg_pow (n : ℕ) : (s ^ n).deg = n • s.deg := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, deg_mul, ih, succ_nsmul]

@[simp] theorem code_pow (n : ℕ) : (s ^ n).code = s.code ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, code_mul, ih, pow_succ]

@[simp] theorem deg_prod {J : Type*} (s : Finset J) (f : J → Sect G d) :
    (∏ j ∈ s, f j).deg = ∑ j ∈ s, (f j).deg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => simp [h, ih]

@[simp] theorem code_prod {J : Type*} (s : Finset J) (f : J → Sect G d) :
    (∏ j ∈ s, f j).code = ∏ j ∈ s, (f j).code := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s h ih => simp [h, ih]

def ofHom (f : x ⟶ y) : Sect G d := ⟨_, _, poly_hasDeg f⟩

@[simp] theorem deg_ofHom (f : x ⟶ y) : (ofHom f).deg = y.level - x.level := rfl
@[simp] theorem code_ofHom (f : x ⟶ y) : (ofHom f).code = poly f := rfl

def map (e : y.level - x.level = s.deg) : x ⟶ y := (s.valid x y e).choose

@[simp] theorem poly_map (e : y.level - x.level = s.deg) :
    poly (s.map e) = s.code := (s.valid x y e).choose_spec

end Sect
end OAI.NumberTheory.Langlands.Probe
