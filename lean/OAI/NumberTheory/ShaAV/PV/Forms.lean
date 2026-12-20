module
public import OAI.NumberTheory.ShaAV.PV.Coord

/-! # Forms on a projective algebraic set -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

open MvPolynomial hiding X

variable (X : PV) {d e : ℕ} {f g : X → ℂ}

/-- Coordinates on the i-th affine open. -/
def aff (x : X) (i j : X.ι) : ℂ := X.coord x j / X.coord x i

theorem exists_smul_normalized {ι : Type} [Fintype ι] [LinearOrder ι]
    {u : ι → ℂ} (hne : u ≠ 0) :
    ∃ (v : ι → ℂ) (c : ℂ), Normalized v ∧ u = c • v := by
  classical
  let s := Finset.univ.filter (fun i => u i ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, by simpa [s] using hi⟩)
  let i := s.min' hs
  have hi : u i ≠ 0 := (Finset.mem_filter.mp (s.min'_mem hs)).2
  refine ⟨(u i)⁻¹ • u, u i, ⟨i, inv_mul_cancel₀ hi, fun j hj => ?_⟩, ?_⟩
  · have h : u j = 0 := not_not.mp fun hj' => hj.not_ge (s.min'_le _ (by simp [s, hj']))
    simp [h]
  · exact (smul_inv_smul₀ hi _).symm

theorem cut_smul {u : X.ι → ℂ} (hne : u ≠ 0)
    (h : ∀ (d : ℕ) (P : MvPolynomial X.ι ℂ), P.IsHomogeneous d →
      (∀ x, P.eval (X.coord x) = 0) → P.eval u = 0) :

    ∃ (x : X) (c : ℂ), u = c • X.coord x := by
  obtain ⟨v,c,hv,rfl⟩ := exists_smul_normalized hne
  have hc : c ≠ 0 := by rintro rfl; exact hne (zero_smul ..)
  obtain ⟨x,rfl⟩ := X.cut hv fun d P hP hvan => by
    have he := h d P hP hvan
    rw [hP.eval_smul] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)
  exact ⟨x,c,rfl⟩

theorem ev_apply (p : MvPolynomial X.ι ℂ) (x : X) :
    X.ev p x = p.eval (X.coord x) := by
  rw [ev, AlgHom.pi_apply, aeval_eq_eval]

theorem ev_X (i : X.ι) : X.ev (MvPolynomial.X i) = X.var i :=
  funext fun x => by rw [ev_apply, eval_X]

theorem mem_forms :
    f ∈ X.forms d ↔ ∃ p : MvPolynomial X.ι ℂ, p.IsHomogeneous d ∧ X.ev p = f :=
  Submodule.mem_map

theorem ev_mem {p : MvPolynomial X.ι ℂ} (hp : p.IsHomogeneous d) :
    X.ev p ∈ X.forms d :=
  X.mem_forms.mpr ⟨p,hp,rfl⟩

theorem var_mem (i : X.ι) : X.var i ∈ X.forms 1 :=
  X.mem_forms.mpr ⟨_, isHomogeneous_X ℂ i, X.ev_X i⟩

theorem forms_zero : X.forms 0 = 1 := by
  rw [forms, homogeneousSubmodule_zero, Submodule.map_one]

theorem forms_one : X.forms 1 = Submodule.span ℂ (Set.range X.var) := by
  rw [forms, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp]
  exact congrArg (fun v : X.ι → X → ℂ => Submodule.span ℂ (Set.range v)) (funext X.ev_X)

theorem const_mem (c : ℂ) : (fun _ => c) ∈ X.forms 0 := by
  rw [forms_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem one_mem : 1 ∈ X.forms 0 := X.const_mem 1

theorem forms_pow (n : ℕ) : X.forms 1 ^ n = X.forms n := by
  rw [forms, ← Submodule.map_pow, homogeneousSubmodule_one_pow]
  rfl

theorem forms_mul (d e : ℕ) : X.forms d * X.forms e = X.forms (d + e) := by
  rw [← X.forms_pow d, ← X.forms_pow e, ← pow_add, X.forms_pow]

theorem mul_mem (hf : f ∈ X.forms d) (hg : g ∈ X.forms e) :
    f * g ∈ X.forms (d + e) := by
  rw [← X.forms_mul]
  exact Submodule.mul_mem_mul hf hg

theorem pow_mem (hf : f ∈ X.forms d) (n : ℕ) : f ^ n ∈ X.forms (d * n) := by
  rw [← X.forms_pow, pow_mul, X.forms_pow]
  exact Submodule.pow_mem_pow _ hf n

instance (d : ℕ) : Module.Finite ℂ (X.forms d) :=
  Module.Finite.iff_fg.mpr ((homogeneousSubmodule_fg ..).map _)
