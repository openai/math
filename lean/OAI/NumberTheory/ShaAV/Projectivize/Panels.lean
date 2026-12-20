module

public import OAI.NumberTheory.ShaAV.Projectivize.Specialization
public import OAI.NumberTheory.ShaAV.Projectivize.Box
import OAI.NumberTheory.ShaAV.Projectivize.Normal
import OAI.NumberTheory.ShaAV.Projectivize.Gauss

/-!
# Encoding a family of rational functions

Consider finitely many rational functions in `σ` variables (as a tuple,
say numerators together with a common denominator), parametrized regularly
by `G`. That is, near each point one can give the data as a nonzero tuple of
polynomials with coefficients regular on that neighborhood.

We select a finite box of monomials, such that the family can be presented
everywhere in those monomials, and **uniquely** up to scaling if one requires
regularity. Indeed, take the monomials appearing in a primitive tuple over
the function field. By normality and Gauss' lemma the primitive tuple is
itself regular everywhere (projectively).
-/

@[expose] public section

noncomputable section

namespace SAV.Projectivize.Chart

open Filter Topology MvPolynomial

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

variable {J σ : Type}

variable (B : Chart G)

/-- Specialization coefficient-wise. -/
def SpPoly (x : G) (p : MvPolynomial σ B.K) (q : MvPolynomial σ ℂ) : Prop :=
  ∀ n, B.Sp x (p.coeff n) (q.coeff n)

namespace SpPoly

variable {B} {x : G} {p p' : MvPolynomial σ B.K} {q q' : MvPolynomial σ ℂ}

lemma add (h : B.SpPoly x p q) (h' : B.SpPoly x p' q') : B.SpPoly x (p+p') (q+q') := by
  intro n
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (h n).add (h' n)

lemma mul (h : B.SpPoly x p q) (h' : B.SpPoly x p' q') : B.SpPoly x (p*p') (q*q') := by
  classical
  intro n
  rw [coeff_mul, coeff_mul]
  exact .sum _ fun _ => (h _).mul (h' _)

lemma base (q : MvPolynomial σ ℂ) : B.SpPoly x (MvPolynomial.map (algebraMap ℂ B.K) q) q := by
  intro n
  rw [coeff_map]
  exact .const _

lemma const {u : B.K} {a : ℂ} (h : B.Sp x u a) :
    B.SpPoly (σ := σ) x (C u) (C a) := by
  classical
  intro n
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact .zero

lemma unique (h : B.SpPoly x p q) (h' : B.SpPoly x p q') : q = q' :=
  MvPolynomial.ext _ _ fun n => (h n).unique (h' n)

lemma form {t : Box J σ} {v : t.Index → B.K} {w : t.Index → ℂ}
    (h : ∀ i, B.Sp x (v i) (w i)) (j) :
    B.SpPoly x (t.form v j) (t.form w j) := by
  intro n
  by_cases hn : n ∈ t.terms j
  · rw [Box.coeff_form_mem _ _ hn, Box.coeff_form_mem _ _ hn]
    exact h _
  · rw [Box.coeff_form_notMem _ _ hn, Box.coeff_form_notMem _ _ hn]
    exact .zero

end SpPoly

variable (S : G → (J → MvPolynomial σ ℂ) → Prop)

/-- Generic solution. -/
def Solution (p : J → MvPolynomial σ B.K) : Prop :=
  ∀ᶠ x in B.generic, ∃ q, S x q ∧ ∀ j, B.SpPoly x (p j) (q j)

/-- A regularly varying line of solutions, over the field of rational
functions in `σ` variables. `S` should describe all polynomial tuples
on the line, including zero. -/
structure Moving : Prop where
  cross {x p q} : S x p → S x q → Cross p q
  saturated {x p q} : S x p → p ≠ 0 → Cross p q → S x q
  regular (x : G) : ∃ p, B.Solution S p ∧
    ∃ q, S x q ∧ q ≠ 0 ∧ ∀ j, B.SpPoly x (p j) (q j)

/-- A panel shows that a particular vector is allowable here; it must extend
as a solution vector across a translate of the chart. -/
def Shows (t : Box J σ) (x : G) (v : t.Index → ℂ) : Prop :=
  ∃ (a : G), x+a ∈ B.U ∧ ∃ P : t.Index → MvPolynomial B.ι ℂ,
    (∀ i, eval (B.c (x+a)) (P i) = v i) ∧
    ∀ y, y+a ∈ B.U → S y (t.form fun i => eval (B.c (y+a)) (P i))

/-- Panels yield well-defined projective coordinates on the whole group. -/
structure GoodBox (t : Box J σ) : Prop where
  cover (x a : G) : x+a ∈ B.U → ∃ P : t.Index → MvPolynomial B.ι ℂ,
    (fun i => eval (B.c (x+a)) (P i)) ≠ 0 ∧
    ∀ y, y+a ∈ B.U → S y (t.form fun i => eval (B.c (y+a)) (P i))
  unique {x v w} : B.Shows S t x v → B.Shows S t x w → Cross v w

namespace Moving

variable {B S}

lemma sol_cross (H : B.Moving S) {p p' : J → MvPolynomial σ B.K}
    (hp : B.Solution S p) (hp' : B.Solution S p') : Cross p p' := by
  intro i j
  ext n
  apply B.sp_ext
  filter_upwards [hp, hp'] with x h h'
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨r, hr, h'⟩ := h'
  refine ⟨_, (h i).mul (h' j) n, ?_⟩
  rw [H.cross hq hr i j]
  exact (h j).mul (h' i) n

/-- Pick a primitive vector spanning the generic solution line. -/
lemma choose_primitive [Finite J] (H : B.Moving S) :
    ∃ p, Primitive p ∧ ∀ q, B.Solution S q → Cross p q := by
  obtain ⟨r, hr, r₀, -, hne, he⟩ := H.regular 0
  have hn : r ≠ 0 := by
    rintro rfl
    apply hne
    funext j
    ext n
    specialize he j n
    simpa using he.unique (by rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact .zero)
  obtain ⟨p, hpr, hp⟩ := exists_poly_primitive r hn
  exact ⟨p, hp, fun _ h => hpr.trans (H.sol_cross hr h) hn⟩

/-- Any vector on the primitive line gives solutions wherever it specializes. -/
lemma specializes (H : B.Moving S) {r : J → MvPolynomial σ B.K}
    (hr : ∀ q, B.Solution S q → Cross r q)
    {x : G} {s : J → MvPolynomial σ ℂ} (hs : ∀ j, B.SpPoly x (r j) (s j)) : S x s := by
  obtain ⟨q, hq, q₀, hq₀, hn, he⟩ := H.regular x
  apply H.saturated hq₀ hn
  intro i j
  apply ((he i).mul (hs j)).unique
  rw [(hr q hq).symm i j]
  exact (he j).mul (hs i)

end Moving

/-- Clearing denominators: a vector of rational functions that specialize at
`x` can be represented up to scale on any chart containing `x`. -/
lemma clear {I : Type} [Finite I] {x a : G} (ha : x+a ∈ B.U)
    {u : I → B.K} {w : I → ℂ} (hw : w ≠ 0) (hu : ∀ i, B.Sp x (u i) (w i)) :
    ∃ (P : I → MvPolynomial B.ι ℂ) (s : B.K),
      (fun i => eval (B.c (x+a)) (P i)) ≠ 0 ∧
      ∀ y, y+a ∈ B.U → ∀ i, B.Sp y (s * u i) (eval (B.c (y+a)) (P i)) := by
  choose f hf he using fun i => (hu i).local_reg
  obtain ⟨P, q, hq, hP⟩ := FracAt.clear (f := fun y i => f i y) (fun i => hf i a ha)
  let e (p : MvPolynomial B.ι ℂ) := B.germ (fun y => eval (B.c (y+a)) p)
  have hs {y} (hy : y+a ∈ B.U) (p) : B.Sp y (e p) (eval (B.c (y+a)) p) :=
    (Reg.eval (B.reg_translate hy) p).sp
  simp only [poly_apply] at hq hP
  refine ⟨P, e q, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    dsimp
    rw [← hP.self_of_nhds i, ← (hu i).unique (he i).self_of_nhds]
    exact mul_ne_zero hq hi
  · intro y hy i
    have eq : e q * u i = e (P i) := by
      apply B.sp_ext
      filter_upwards [B.gen (he i), B.gen hP,
        (B.tendsto_translate a).eventually B.generic_U] with z hz hp ha
      exact ⟨_, (hs ha _).mul hz, (hp i).symm ▸ hs ha (P i)⟩
    rw [eq]
    exact hs hy _

namespace Moving

open Box

variable {B S} {p : J → MvPolynomial σ B.K}

/-- At each point a scalar multiple of the primitive vector specializes
and stays nonzero. -/
lemma rescale (H : B.Moving S) (hp : Primitive p)
    (h : ∀ q, B.Solution S q → Cross p q) (x : G) :
    ∃ (r : B.K) (w : (ofTuple p).Index → ℂ),
      w ≠ 0 ∧ ∀ i, B.Sp x (r * vec p i) (w i) := by
  classical
  obtain ⟨q, hq, q', -, hn, he⟩ := H.regular x
  obtain ⟨f, hf⟩ := hp.factor q (h q hq)
  -- Every coefficient of f works for regularity.
  have hmem (j a b) : f.coeff b * (p j).coeff a ∈ B.O x := by
    rw [mul_comm]
    exact B.normal _ _ (coeff_prod_integral (B.O x).toSubring (p j) f (fun n => by
      rw [← hf]
      exact (he j n).mem) a b)
  -- Some one must keep us nonzero.
  by_contra! bad
  have hz (j a b) : B.Sp x (f.coeff b * (p j).coeff a) 0 := by
    by_cases ha : a ∈ (p j).support
    · have hvec (i : (ofTuple p).Index) : ∃ z, B.Sp x (f.coeff b * vec p i) z := hmem _ _ _
      choose w hw using hvec
      have e : w = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := bad (f.coeff b) w hne
        exact hi (hw i)
      rw [e] at hw
      exact hw ⟨j, a, ha⟩
    · rw [notMem_support_iff.mp ha, mul_zero]
      exact .zero
  apply hn
  funext j
  ext n
  rw [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  apply (he j n).unique
  rw [hf, mul_comm, coeff_mul]
  simpa using Sp.sum (Finset.antidiagonal n) (fun ab => hz j ab.2 ab.1)

lemma panel_lift (hp : Primitive p) (h : ∀ q, B.Solution S q → Cross p q)
    {x : G} {v} (hv : B.Shows S (ofTuple p) x v) :
    ∃ s : B.K, ∀ i, B.Sp x (s * vec p i) (v i) := by
  obtain ⟨a, ha, P, e, hP⟩ := hv
  let u i := B.germ (fun y => eval (B.c (y+a)) (P i))
  have hu {y} (hy : y+a ∈ B.U) (i) : B.Sp y (u i) (eval (B.c (y+a)) (P i)) :=
    (Reg.eval (B.reg_translate hy) (P i)).sp
  have sol : B.Solution S ((ofTuple p).form u) :=
    ((B.tendsto_translate a).eventually B.generic_U).mono
      fun y hy => ⟨_, hP y hy, SpPoly.form (hu hy)⟩
  obtain ⟨s, hs⟩ := vec_of_cross hp (h _ sol)
  refine ⟨s, fun i => ?_⟩
  change B.Sp x ((s • vec p) i) (v i)
  rw [← hs, ← e]
  exact hu ha i

/-- Existence and uniqueness of panels for the right box. -/
theorem goodBox [Finite J] (H : B.Moving S) : ∃ t, B.GoodBox S t := by
  obtain ⟨p, hp, h⟩ := H.choose_primitive
  refine ⟨ofTuple p, ?_, ?_⟩
  · intro x a ha
    obtain ⟨r, w, hw, hr⟩ := H.rescale hp h x
    obtain ⟨P, s, hn, hP⟩ := B.clear ha hw hr
    refine ⟨P, hn, fun y hy => ?_⟩
    let u := s • r • vec p
    refine H.specializes (r := (ofTuple p).form u) ?_ (SpPoly.form (hP y hy))
    intro q hq i j
    simp only [u, form_smul, form_vec, mul_assoc]
    rw [h q hq i j]
  · intro x v w hv hw i j
    obtain ⟨r, hr⟩ := panel_lift hp h hv
    obtain ⟨s, hs⟩ := panel_lift hp h hw
    apply ((hr i).mul (hs j)).unique
    have e : r * vec p i * (s * vec p j) = r * vec p j * (s * vec p i) := by ac_rfl
    rw [e]
    exact (hr j).mul (hs i)

end Moving

end SAV.Projectivize.Chart
