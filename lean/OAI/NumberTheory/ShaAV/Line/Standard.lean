module
public import OAI.NumberTheory.ShaAV.AV.Basic
public import OAI.NumberTheory.ShaAV.Line.Full

/-!
# Standard projective embeddings of abelian varieties

This lightweight interface records the addition and multiplication polynomials
we use, including their descent and the scalar identities expressing compatibility
of the underlying rigidified line bundle isomorphisms.

The construction (`ShaAV.Line.StandardProof`) proves `AV.Standard` whenever the
embedding is full with symmetric O(1), using the theorem of the cube.
-/

public section
noncomputable section

namespace SAV.AV
open OAI.NumberTheory.ShaFiniteness

variable (X : AV)

/-- Witness data; see `Standard`. -/
structure LawData where
  normer : ℤ → X → ℂ
  para : X → X → ℂ
  mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ
  addPoly : X.ι → X.ι → MvPolynomial (X.prod X).ι ℂ

/-- Properties of the chosen multiplication and addition laws. -/
structure LawData.Valid (D : LawData X) : Prop where
  normer_ne_zero (n x) : D.normer n x ≠ 0
  normer_zero (n) : D.normer n 0 = 1
  para_ne_zero (x y) : D.para x y ≠ 0
  para_zero_right (x) : D.para x 0 = 1
  para_zero_left (y) : D.para 0 y = D.normer (-1) y
  para_self (x) : D.para x x = D.normer 2 x
  normer_mul (m n : ℤ) (x) :
    D.normer (m * n) x = D.normer m (n • x) * D.normer n x ^ (m.natAbs ^ 2)
  para_zsmul (n : ℤ) (x y) :
    D.para (n • x) (n • y) * D.normer n x ^ 2 * D.normer n y ^ 2 =
      D.para x y ^ (n.natAbs ^ 2) * D.normer n (x + y) * D.normer n (x - y)
  mulPoly_homogeneous (n i) : (D.mulPoly n i).IsHomogeneous (n.natAbs ^ 2)
  mulPoly_eval (n x i) :
    (D.mulPoly n i).eval (X.coord x) = D.normer n x * X.coord (n • x) i
  addPoly_homogeneous (i j) : (D.addPoly i j).IsHomogeneous 2
  addPoly_eval (x y i j) :
    (D.addPoly i j).eval ((X.prod X).coord (x, y)) =
      D.para x y * X.coord (x + y) i * X.coord (x - y) j
  normer_act (g : AutC) (hg : X.Stable g) (n x) :
    D.normer n (X.act g x) = g (D.normer n x)
  para_act (g : AutC) (hg : X.Stable g) (x y) :
    D.para (X.act g x) (X.act g y) = g (D.para x y)
  mulPoly_map (g : AutC) (hg : X.Stable g) (n i) :
    (D.mulPoly n i).map g.toRingHom = D.mulPoly n i
  addPoly_map (g : AutC) (hg : X.Stable g) (i j) :
    (D.addPoly i j).map g.toRingHom = D.addPoly i j

/-- The projective section ring is saturated in all nonnegative degrees, and
we have rigidified multiplication and addition laws over fields of definition.
In particular O(1) is symmetric. -/
class Standard : Prop where
  full : X.Full
  exists_laws : ∃ D : LawData X, D.Valid X

private def laws : LawData X :=
  have : Nonempty (LawData X) := ⟨⟨0, 0, 0, 0⟩⟩
  Classical.epsilon (LawData.Valid X)

/-- Scalar in O_x(n²) / O_{nx}(1), normalized to 1 at 0.
Multiplying coordinates of nx by this gives forms in x. -/
def normer : ℤ → X → ℂ := (laws X).normer

/-- Scalar in O_x(2) O_y(2) / (O_{x+y}(1) O_{x-y}(1)), normalized to 1 at (0,0).
Multiplying products of coordinates of x+y, x-y by this gives forms in (x,y). -/
def para : X → X → ℂ := (laws X).para

/-- Multiplication polynomials, degree n². -/
def mulPoly : ℤ → X.ι → MvPolynomial X.ι ℂ := (laws X).mulPoly

/-- Duplication polynomials. -/
@[expose] def dup : X.ι → MvPolynomial X.ι ℂ := X.mulPoly 2

/-- Addition polynomials for (x+y,x-y), degree 2 on Segre coordinates.
First index for output x+y, second for x-y. -/
def addPoly : X.ι → X.ι → MvPolynomial (X.prod X).ι ℂ := (laws X).addPoly

variable [X.Standard]

theorem full : X.Full := Standard.full

private theorem spec : (laws X).Valid X :=
  Classical.epsilon_spec (Standard.exists_laws (X := X))

@[simp]
theorem normer_ne_zero (n : ℤ) (x : X) : X.normer n x ≠ 0 :=
  (spec X).normer_ne_zero n x

@[simp]
theorem normer_zero (n : ℤ) : X.normer n 0 = 1 :=
  (spec X).normer_zero n

@[simp]
theorem para_ne_zero (x y : X) : X.para x y ≠ 0 :=
  (spec X).para_ne_zero x y

@[simp]
theorem para_zero_right (x : X) : X.para x 0 = 1 :=
  (spec X).para_zero_right x

theorem para_zero_zero : X.para 0 0 = 1 :=
  X.para_zero_right _

theorem para_zero_left (y : X) : X.para 0 y = X.normer (-1) y :=
  (spec X).para_zero_left y

theorem para_self (x : X) : X.para x x = X.normer 2 x :=
  (spec X).para_self x

theorem normer_mul (m n : ℤ) (x : X) :
    X.normer (m * n) x = X.normer m (n • x) * X.normer n x ^ (m.natAbs ^ 2) :=
  (spec X).normer_mul m n x

theorem para_zsmul (n : ℤ) (x y : X) :
    X.para (n • x) (n • y) * X.normer n x ^ 2 * X.normer n y ^ 2 =
      X.para x y ^ (n.natAbs ^ 2) * X.normer n (x + y) * X.normer n (x - y) :=
  (spec X).para_zsmul n x y

theorem mulPoly_homogeneous (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).IsHomogeneous (n.natAbs ^ 2) :=
  (spec X).mulPoly_homogeneous n i

theorem mulPoly_eval (n : ℤ) (x : X) (i : X.ι) :
    (X.mulPoly n i).eval (X.coord x) = X.normer n x * X.coord (n • x) i :=
  (spec X).mulPoly_eval n x i

theorem dup_homogeneous (i : X.ι) : (X.dup i).IsHomogeneous 4 :=
  X.mulPoly_homogeneous 2 i

theorem dup_eval (x : X) (i : X.ι) :
    (X.dup i).eval (X.coord x) = X.normer 2 x * X.coord ((2 : ℕ) • x) i := by
  simpa only [dup, two_smul] using X.mulPoly_eval 2 x i

theorem addPoly_homogeneous (i j : X.ι) :
    (X.addPoly i j).IsHomogeneous 2 :=
  (spec X).addPoly_homogeneous i j

theorem addPoly_eval (x y : X) (i j : X.ι) :
    (X.addPoly i j).eval ((X.prod X).coord (x, y)) =
      X.para x y * X.coord (x + y) i * X.coord (x - y) j :=
  (spec X).addPoly_eval x y i j

private theorem form_of_poly (Y : PV) {d : ℕ} {f : Y → ℂ} {p : MvPolynomial Y.ι ℂ}
    (hp : p.IsHomogeneous d) (hf : ∀ y, p.eval (Y.coord y) = f y) :
    f ∈ Y.forms d := by
  refine ⟨p, hp, funext fun y => ?_⟩
  change MvPolynomial.aeval (Y.coord y) p = _
  simpa only [MvPolynomial.aeval_eq_eval] using hf y

theorem normer_mem (n : ℤ) (i : X.ι) :
    (fun x => X.normer n x * X.coord (n • x) i) ∈ X.forms (n.natAbs ^ 2) :=
  form_of_poly X (X.mulPoly_homogeneous n i) (fun x => X.mulPoly_eval n x i)

theorem para_mem (i j : X.ι) :
    (fun p : X.prod X =>
      X.para p.1 p.2 * X.coord (p.1 + p.2) i * X.coord (p.1 - p.2) j)
      ∈ (X.prod X).forms 2 :=
  form_of_poly _ (X.addPoly_homogeneous i j) (fun p => X.addPoly_eval p.1 p.2 i j)

variable {X} {g : AutC}

theorem Stable.normer_act (hg : X.Stable g) (n : ℤ) (x : X) :
    X.normer n (X.act g x) = g (X.normer n x) :=
  (spec X).normer_act g hg n x

theorem Stable.para_act (hg : X.Stable g) (x y : X) :
    X.para (X.act g x) (X.act g y) = g (X.para x y) :=
  (spec X).para_act g hg x y

theorem Stable.mulPoly_map (hg : X.Stable g) (n : ℤ) (i : X.ι) :
    (X.mulPoly n i).map g.toRingHom = X.mulPoly n i :=
  (spec X).mulPoly_map g hg n i

theorem Stable.dup_map (hg : X.Stable g) (i : X.ι) :
    (X.dup i).map g.toRingHom = X.dup i :=
  hg.mulPoly_map 2 i

theorem Stable.addPoly_map (hg : X.Stable g) (i j : X.ι) :
    (X.addPoly i j).map g.toRingHom = X.addPoly i j :=
  (spec X).addPoly_map g hg i j

variable {F : Amb} {x y : X}

theorem Defined.normer_mem (h : X.Defined F) (n : ℤ) (hx : X.Rat F x) :
    X.normer n x ∈ F :=
  mem_iff_fixed.mpr fun _ hg => by rw [← (h hg).normer_act, hx.act hg]

theorem Defined.para_mem (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.para x y ∈ F :=
  mem_iff_fixed.mpr fun _ hg => by rw [← (h hg).para_act, hx.act hg, hy.act hg]

theorem Defined.mulPoly_coeff_mem (h : X.Defined F) (n : ℤ) (i : X.ι) (d) :
    (X.mulPoly n i).coeff d ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← MvPolynomial.coeff_map, (h hg).mulPoly_map]

theorem Defined.dup_coeff_mem (h : X.Defined F) (i : X.ι) (d) :
    (X.dup i).coeff d ∈ F :=
  h.mulPoly_coeff_mem 2 i d

theorem Defined.addPoly_coeff_mem (h : X.Defined F) (i j : X.ι) (d) :
    (X.addPoly i j).coeff d ∈ F := by
  refine mem_iff_fixed.mpr fun g hg => ?_
  change g.toRingHom _ = _
  rw [← MvPolynomial.coeff_map, (h hg).addPoly_map]

end SAV.AV
