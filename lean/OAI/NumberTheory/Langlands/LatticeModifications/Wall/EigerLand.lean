module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Animator
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Fan
public import OAI.NumberTheory.Langlands.AG.WP.Vec
public import OAI.NumberTheory.Langlands.AG.Space
public import OAI.NumberTheory.Langlands.AG.QC.Free

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Silo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose

/-!
# Homogeneous coordinates at a peak

We call the underlying constant perfected weighted projective space
the land. We use the convention of (ct:peak-mass), with U of integer
weight 1 and normal coordinates of weight b_i (speed b_i/W).
We take a full divisible word degree D and the corresponding line
(class scaled by W/D for ξ).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Shape
variable {R : Roster} {S : Shape R}

namespace Fan
variable (f : Fan S)

def carrier := ∏ j, (f.b j : ℕ)

lemma carrier_pos : 0 < f.carrier := Finset.prod_pos (fun _ _ => PNat.pos _)

lemma dvd_carrier (j) : (f.b j : ℕ) ∣ f.carrier :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ j)

def w : WP.Weights S.Panel where
  b j := f.b j
  D := f.carrier * f.carrier
  pos _ := PNat.pos _
  posD := Nat.mul_pos f.carrier_pos f.carrier_pos
  dvd j := (f.dvd_carrier j).trans (dvd_mul_right ..)
  large i j := Nat.mul_le_mul
    (Nat.le_of_dvd f.carrier_pos (f.dvd_carrier i))
    (Nat.le_of_dvd f.carrier_pos (f.dvd_carrier j))

/-- Scaling so that order of the boundary gives loss. -/
def unitSlope : ℝ := (f.W : ℝ) / f.w.D

lemma unitSlope_pos : 0 < f.unitSlope :=
  div_pos f.W_pos (Nat.cast_pos.mpr f.w.posD)
end Fan

/-- Linear forms, normal blocks. -/
abbrev Shape.landForms (S : Shape R) (j : S.Panel) :=
  QC.free (Space.pt R.k) (S.Seat j)

abbrev Shape.LandVec (S : Shape R) (A : R.Alg) :=
  WP.Vec (A := A) S.landForms (() : (Space.pt R.k) A)

def Shape.landCoord {A : R.Alg} (z : S.LandVec A) (j : S.Panel) (k : S.Seat j) : A :=
  z.v j (Finsupp.single k 1)

namespace Fan
variable (f : Fan S)

abbrev wp := WP.space f.w S.landForms

/-- Weighted projective space, perfected. -/
def land : Space R.k := f.wp.perfection R.p

def γ : f.land ⟶ f.wp := Space.perfection.proj _ _

def line : QC.Line f.land := (WP.line f.w S.landForms).pull f.γ

def boundary : f.line.sheaf.Sec := (WP.boundary f.w S.landForms).pull f.γ

variable {A : R.Alg}

/-- Represented by homogeneous coordinates. -/
def Represents (z : S.LandVec A) (x : f.land A) : Prop :=
  ∃ hz : WP.Vec.Regular f.w z, z.pt hz = f.γ.app x


/-! ## Animator precision -/

variable (T : Trait S) (N : Precision S)
variable {B : R.Alg}

/-- For the animator correction use exponent p^(-g). -/
def g : ℕ := f.k + 10

def δ : ℝ := ((R.p ^ f.g : ℕ) : ℝ)⁻¹

lemma δ_pos : 0 < f.δ := by
  have : 0 < R.p := (Fact.out : R.p.Prime).pos
  unfold δ
  positivity

lemma δ_small : f.δ ≤ f.step / 1024 := by
  rw [δ, step, ← one_div, ← one_div, div_div]
  have p : 2 ≤ R.p := (Fact.out : R.p.Prime).two_le
  have d : 0 < (f.P : ℝ) := by exact_mod_cast f.P_pos
  apply one_div_le_one_div_of_le (by positivity)
  rw [P, g, pow_add]
  exact_mod_cast Nat.mul_le_mul_left (R.p ^ f.k)
    (show 2 ^ 10 ≤ R.p ^ 10 from Nat.pow_le_pow_left p _)

/-- The correction scalar as a function of the parameter. -/
def gnat (t : R.Coord A) : R.Coord A := R.margin (f.k + 9) t

@[simp] lemma gnat_zero : f.gnat (0 : R.Coord A) = 0 :=
  R.margin_zero _

lemma gnat_map (φ : A ⟶ B) (t : R.Coord A) :
    R.line.map φ (f.gnat t) = f.gnat (R.line.map φ t) :=
  R.map_margin ..

lemma gnat_pow (t : R.Coord A) : f.gnat t ^ (R.p ^ f.g) = t :=
  R.margin_pow ..

lemma gnat_sq_dvd (t : R.Coord A) : f.gnat t * f.gnat t ∣ t := by
  nth_rw 3 [← f.gnat_pow t]
  rw [← pow_two]
  exact pow_dvd_pow _ (one_lt_pow₀ (Fact.out : R.p.Prime).one_lt (by unfold g; omega))


lemma gnat_sq_dvd_input (t : R.Coord A) (i) :
    f.gnat t * f.gnat t ∣ T.input.app t i := by
  apply (f.gnat_sq_dvd t).trans
  change _ ∣ Polynomial.aeval t (T.q i)
  have hx : Polynomial.X ∣ T.q i :=
    Polynomial.X_dvd_iff.mpr ((Polynomial.coeff_zero_eq_eval_zero _).trans (T.vanishes i))
  simpa using map_dvd (Polynomial.aeval t) hx

lemma gnat_sq_dvd_adjust (t : R.Coord A) (e : S.inputs A) (i) :
    f.gnat t * f.gnat t ∣ T.adjust N t e i :=
  dvd_add (f.gnat_sq_dvd_input T t i) (dvd_mul_of_dvd_left (by
    apply (f.gnat_sq_dvd t).trans
    cases N i with
    | none => exact dvd_zero _
    | some n => exact dvd_pow_self _ n.pos.ne') _)


def d : R.line ⟶ R.line where
  app := f.gnat
  naturality φ t := (f.gnat_map φ t).symm

/-- Animator family at the cap precision for unperturbed tags. -/
def air {l : ℕ∞} (hl : 0 < l) : Air S l where
  pos := hl
  q := T.input
  d := f.d
  dvd := f.gnat_sq_dvd_input T
  d_zero := f.gnat_zero
  q_zero := T.input_zero

end Fan


variable {A B : R.Alg}

namespace Shape

def landVec (u : A) (v : (j : S.Panel) → S.Seat j → A) : S.LandVec A :=
  ⟨u, fun j => Finsupp.linearCombination A (v j)⟩

lemma land_ext {z y : S.LandVec A} (hu : z.u = y.u)
    (hv : ∀ j i, landCoord z j i = landCoord y j i) : z = y :=
  WP.Vec.ext hu (funext fun j =>
    (QC.freeBasis (A := A) (X := Space.pt R.k) (S.Seat j) ()).ext (hv j))

@[simp] lemma landVec_u (u : A) (v : (j : S.Panel) → S.Seat j → A) :
    (landVec u v).u = u := rfl

@[simp] lemma landCoord_vec (u : A) (v : (j : S.Panel) → S.Seat j → A) (j i) :
    landCoord (landVec u v) j i = v j i :=
  by
    change Finsupp.linearCombination A (v j) (Finsupp.single i 1) = _
    rw [Finsupp.linearCombination_single, one_smul]

lemma landCoord_map (z : S.LandVec A) (φ : A ⟶ B) (j i) :
    landCoord (z.map φ rfl) j i = φ (landCoord z j i) := by
  have h := WP.Vec.map_v φ rfl z j ((QC.freeGen (Space.pt R.k) i).eval ())
  erw [QC.Sec.naturality] at h
  exact h

lemma landCoord_scale (f : Fan S) (z : S.LandVec A) (s : A) (j i) :
    landCoord (z.scale f.w s) j i = s ^ (f.b j:ℕ) * landCoord z j i := rfl

end Shape

namespace Fan
variable {f : Fan S}

lemma Represents.regular {z : S.LandVec A} {x} (h : f.Represents z x) :
    z.Regular f.w := h.choose

lemma Represents.eq {z : S.LandVec A} {x} (h : f.Represents z x) :
    z.pt h.regular = f.γ.app x := h.choose_spec

lemma Represents.map {z : S.LandVec A} {x} (h : f.Represents z x) (φ : A ⟶ B) :
    f.Represents (z.map φ rfl) (f.land.map φ x) :=
  ⟨h.regular.map φ rfl, by
    erw [← WP.Vec.map_pt _ _ h.regular, h.eq, f.γ.naturality]⟩

lemma Represents.scale {z : S.LandVec A} {x} (h : f.Represents z x)
    {s} (hs : IsUnit s) :
    f.Represents (z.scale f.w s) x :=
  ⟨h.regular.scale hs, (WP.Vec.pt_scale h.regular hs).trans h.eq⟩

end Fan

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
