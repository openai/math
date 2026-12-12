module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Coordinates
public import OAI.NumberTheory.Transcendence.Groups.Moment

/-!
# GL coordinates and matrix coefficients

Regular functions on GL are polynomials in matrix and inverse entries;
via moment tensors they're also matrix coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type} [DecidableEq n] [Fintype n]

@[fun_prop]
theorem regular_glEntries : Regular (glEntries (R := ℂ) (n := n)) := by
  apply regular_pi
  rintro ⟨(_|_), i, j⟩
  · change Regular (fun x : GL n ℂ => x.val i j)
    fun_prop
  · change Regular (fun x : GL n ℂ => (x⁻¹).val i j)
    fun_prop

theorem zInducing_glEntries : ZInducing (glEntries (R := ℂ) (n := n)) := by
  let read (x : Bool × n × n → ℂ) (b : Bool) := Matrix.of fun i j => x (b,i,j)
  have hr (b : Bool) : Regular (fun x => read x b) := by
    unfold read
    fun_prop
  exact zInducing_units.of_factors regular_glEntries ((hr false).prodMk (hr true)) (fun _ => rfl)

theorem twist_glEntries (σ : GalC) (x : GL n ℂ) :
    twist σ (glEntries x) = glEntries (twist σ x) := by
  rw [twist_gl_eq_map, glEntries_map]
  rfl

theorem equivariantOver_glEntries {K : Type} [Field K] [Algebra K ℂ] :
    EquivariantOver K (glEntries (R := ℂ) (n := n)) :=
  fun σ _ x => twist_glEntries σ x

theorem regular_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_iff_polynomial

theorem regular_GL_on_iff {s : Set (GL n ℂ)} {f : s → ℂ} :
    Regular f ↔ ∃ p : MvPolynomial (Bool × n × n) ℂ,
      ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_iff_polynomial

theorem Regular.exists_coeff {f : GL n ℂ → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g, f g = v ⬝ᵥ ((e.eval g).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g)⟩

theorem Regular.exists_coeff_on {s : Set (GL n ℂ)} {f : s → ℂ} (hf : Regular f) :
    ∃ (e : TensorExpr) (u v : e.idx n → ℂ),
      ∀ g : s, f g = v ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  obtain ⟨p, hp⟩ := regular_GL_on_iff.mp hf
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly.{0,0} p
  exact ⟨e, u, v, fun g => (hp g).symm.trans (h ℂ g.val)⟩

variable {ι : Type*} [Finite ι]

lemma exists_coeff_poly_family {K : Type} [CommRing K] [Algebra K ℂ]
    (p : ι → MvPolynomial (Bool × n × n) K) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : GL n ℂ), aeval (glEntries g) (p i) =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun i => (p i).totalDegree).bddAbove
  obtain ⟨e, u, h⟩ := exists_coeff_polys.{0,0} n d
  choose v hv using fun i => h K (p i) (hd ⟨i, rfl⟩)
  refine ⟨e, fun j => (u j : K), v, fun i g => ?_⟩
  rw [hv i ℂ g, show algebraMap K ℂ ∘ (fun i => (u i : K)) = (fun i => (u i : ℂ)) from
    funext fun _ => _root_.map_intCast _ _]

lemma exists_coeff_on_family {s : Set (GL n ℂ)} {f : ι → s → ℂ} (hf : ∀ i, Regular (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → ℂ) (v : ι → e.idx n → ℂ),
      ∀ i (g : s), f i g = v i ⬝ᵥ ((e.eval g.val).val *ᵥ u) := by
  choose p hp using fun i => regular_GL_on_iff.mp (hf i)
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩

end OAI.NumberTheory.Transcendence.Groups
