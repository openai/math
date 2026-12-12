module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RWeight
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDefs

/-!
# Ray estimates for nilpotent orbits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Set Filter Topology Matrix


open scoped Matrix.Norms.Operator
open Asymptotics

/-- Presentation of a filtration by images of projections `r`, translated by `g`. -/
@[ext]
structure Fr (n : Type) where
  r : ℤ → Mat n
  g : Mat n

variable {r n : Type} [Fintype r] [DecidableEq n] [Fintype n]

/-- Pencil with real arguments. -/
def lin (N : r → Mat n) (y : r → ℝ) := pencil N (fun i => y i)

def imVec (y : r → ℝ) : r → ℂ := fun i => Complex.I * y i

namespace Fr

variable (f : Fr n)

def Valid : Prop := (∀ p, f.r p * f.r p = f.r p) ∧ IsUnit f.g

def columns (p : ℤ) : Mat n := f.g * f.r p

def fil : Filtration n := fun p => LinearMap.range (f.columns p).mulVecLin

def act (h : Mat n) : Fr n := ⟨f.r, h * f.g⟩

/-- Point in many-variable orbit with imaginary parts `y` and real parts zero. -/
def atY (N : r → Mat n) (y : r → ℝ) : Fr n :=
  f.act (shift N (imVec y))

variable (B : Pairing n)

/-- Gram matrix, complemented on the kernel. -/
def gram (p : ℤ) : Mat n :=
  (f.columns p)ᴴ * B.Q * f.columns p + (1 - f.r p)ᴴ * (1 - f.r p)

def steps : Finset ℤ := Finset.Icc (-B.L) (B.L + 1)

/-- Denominator. -/
def den : ℂ := ∏ p ∈ steps B, (f.gram B p).det

/-- Numerator of filtration projector. -/
def pNum (p : ℤ) : Mat n :=
  (∏ j ∈ (steps B).erase p, (f.gram B j).det) •
    (f.columns p * (f.gram B p).adjugate * (f.columns p)ᴴ * B.Q)

def aNum : Mat n := ∑ p ∈ B.steps,
  (-2 * Complex.I * p : ℂ) • (f.pNum B p - f.pNum B (p + 1))

def hNum : Mat n := B.Q * ∑ p ∈ B.steps,
  ((-1 : ℂ) ^ p) • (f.pNum B p - f.pNum B (p + 1))

end Fr

/-- Horizontal nilpotent orbit with positivity in the cone y > c. -/
structure Orbit (B : Pairing n) (N : r → Mat n) (f : Fr n) (c : ℝ) : Prop
    extends B.Logs N where
  valid : f.Valid
  pos (y : r → ℝ) : (∀ i, c < y i) → B.Positive (f.atY N y).fil
  lowers (i : r) : Lowers (N i) f.fil

/-- Estimates along rays t•y. Degree and weights depend only on N. -/
structure RayBounds (B : Pairing n) (N : r → Mat n) (f : Fr n) : Prop where
  den (y : r → ℝ) (hy : ∀ i, 0 < y i) :
    (fun t : ℝ => (f.atY N (t • y)).den B)
      =O[atTop] (fun t : ℝ => t ^ mwDegree (∑ i, N i))
  limit : ∃ (g : Fr n) (k : ℂ), Orbit B N g 0 ∧ k ≠ 0 ∧
    ∀ y : r → ℝ, (∀ i, 0 < y i) →
      Tendsto (fun t : ℝ => (f.atY N (t • y)).den B / (t:ℂ) ^ mwDegree (∑ i, N i))
        atTop (𝓝 (k * (g.atY N y).den B))
  a (y : r → ℝ) (hy : ∀ i, 0 < y i) :
    (fun t : ℝ => (f.atY N (t • y)).aNum B - (f.atY N (t • y)).den B • lin N (t • y))
      =O[atTop] (fun t : ℝ => t ^ mwDegree (∑ i, N i))
  h (y : r → ℝ) (hy : ∀ i, 0 < y i) (w : ℤ) (v : n → ℂ)
      (hv : v ∈ mw (∑ i, N i) w) :
    (fun t : ℝ => (f.atY N (t • y)).hNum B *ᵥ v)
      =O[atTop] (fun t : ℝ => t ^ ((mwDegree (∑ i, N i) : ℤ) + w))
  joint (hN : ∀ i, Groups.IsRationalPoint ℚ (N i))
      {ι : Type} [LinearOrder ι] [Fintype ι] (s : ι → Finset r) (hs : Antitone s) :
    ∃ (S : Mat n) (w : ι → n → ℤ),
      IsUnit S ∧ Groups.IsRationalPoint ℚ S ∧
      ∀ j, FitsMW (∑ i ∈ s j, N i) S (w j)

/-- Local CDK: one-ray estimates. -/
class RayTheorem : Prop where
  bounds {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {B : Pairing n} {N : r → Mat n} {f : Fr n} {c : ℝ} :
    Orbit B N f c → RayBounds B N f

section

variable {α : Type*} [Zero α]

def mask [DecidableEq r] (s : Finset r) (u : r → α) (i : r) : α :=
  if i ∈ s then u i else 0

end

omit [Fintype r] in
@[simp] lemma imVec_add (x y : r → ℝ) : imVec (x+y) = imVec x + imVec y := by
  ext1; simp [imVec, mul_add]

omit [Fintype r] in
@[simp] lemma im_imVec (y : r → ℝ) (i : r) : (imVec y i).im = y i := by simp [imVec]

omit [Fintype r] in
lemma imVec_mask [DecidableEq r] (s : Finset r) (y : r → ℝ) :
    imVec (mask s y) = mask s (imVec y) := by
  ext1 i; by_cases hi:i ∈ s <;> simp [hi, mask, imVec]

omit [DecidableEq n] [Fintype n] in
lemma lin_add (N : r → Mat n) (x y : r → ℝ) :
    lin N (x+y) = lin N x + lin N y := by
  simp [lin, pencil, add_smul, Finset.sum_add_distrib]

omit [DecidableEq n] [Fintype n] in
lemma lin_smul (N : r → Mat n) (t : ℝ) (y : r → ℝ) :
    lin N (t • y) = (t:ℂ) • lin N y := by
  simp only [lin, pencil, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Finset.smul_sum, mul_smul]

omit [DecidableEq n] [Fintype n] in
lemma pencil_imVec (N : r → Mat n) (y : r → ℝ) :
    pencil N (imVec y) = Complex.I • lin N y := by
  simp only [pencil, imVec, lin, mul_smul, Finset.smul_sum]

namespace Fr

variable {f : Fr n} {h : Mat n}

lemma Valid.act (hf : f.Valid) (hh : IsUnit h) : (f.act h).Valid :=
  ⟨hf.1, hh.mul hf.2⟩

omit [DecidableEq n] in
lemma columns_act (f : Fr n) (h : Mat n) (p : ℤ) :
    (f.act h).columns p = h * f.columns p := mul_assoc ..

lemma act_one (f : Fr n) : f.act 1 = f := by simp [act]

omit [DecidableEq n] in
lemma act_act (f : Fr n) (h k : Mat n) : (f.act h).act k = f.act (k*h) := by
  simp [act, mul_assoc]

omit [DecidableEq n] in
lemma fil_act (f : Fr n) (h : Mat n) :
    (f.act h).fil = push h f.fil := by
  ext1 p
  unfold push fil
  rw [columns_act, mulVecLin_mul, LinearMap.range_comp]

lemma fil_atY (f : Fr n) (N : r → Mat n) (y : r → ℝ) :
    (f.atY N y).fil = push (shift N (imVec y)) f.fil := fil_act ..


lemma Valid.atY (hf : f.Valid) (N : r → Mat n) (y : r → ℝ) :
    (f.atY N y).Valid := hf.act (NormedSpace.isUnit_exp _)

end Fr

variable {R : ℤ → Mat n} {F : Filtration n}

lemma ProjectsFil.valid (h : ProjectsFil R F) : (Fr.mk R 1).Valid :=
  ⟨fun p => Matrix.ext_of_mulVec_single fun i => by
    rw [←mulVec_mulVec]; exact (h p).fix _ ((h p).mem _), isUnit_one⟩

lemma ProjectsFil.fil (h : ProjectsFil R F) : (Fr.mk R 1).fil = F := by
  ext p x
  simp only [Fr.fil, Fr.columns, one_mul]
  exact ⟨by rintro ⟨y, rfl⟩; exact (h p).mem _, fun hx => ⟨x, (h p).fix _ hx⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
