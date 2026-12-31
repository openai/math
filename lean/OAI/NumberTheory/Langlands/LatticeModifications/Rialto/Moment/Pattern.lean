module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Revolve
public import OAI.NumberTheory.Langlands.LatticeModifications.Regalia.Regalia
public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

/-!
# Revolving the cost table

Defines the transferred stencil form from a bare form.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type}

structure Pattern (ι : Type) where
  a : ℕ
  b : ℕ
  A : Regalia ι
  B : Regalia ι

namespace Pattern

variable (P : Pattern ι)

def m := P.a + P.b

def g : MvPolynomial ι ℚ := P.B.normal X 0

structure Sound (n : ℕ) : Prop where
  dim : n = 2 * P.m
  homogeneous_A : P.A.Homog P.a
  monic_A : P.A.Monic P.a
  homogeneous_B : P.B.Homog P.b
  monic_B : P.B.Monic P.b

def north : Plane ι := P.A.normal hor (-ver)
def east : Plane ι := P.B.normal hor (-ver)

section
variable {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (x : ι → R) (v : R)

private lemma readout_normal (q : Regalia ι) :
    readout x v (q.normal hor (-ver)) = q.normal x (-v) := by
  simpa [Function.comp_def] using q.map_normal hor (readout x v).toRingHom (-ver)

@[simp] lemma readout_north :
    readout x v P.north = P.A.normal x (-v) := readout_normal ..

@[simp] lemma readout_east :
    readout x v P.east = P.B.normal x (-v) := readout_normal ..

end

variable {P} {n : ℕ}

lemma Sound.upright_north (h : P.Sound n) : Upright P.a P.north where
  homogeneous := h.homogeneous_A.homogeneous_normal _ homogeneous_hor _ homogeneous_ver.neg
  apex := by simp [h.monic_A.normal_empty]

lemma Sound.upright_east (h : P.Sound n) : Upright P.b P.east where
  homogeneous := h.homogeneous_B.homogeneous_normal _ homogeneous_hor _ homogeneous_ver.neg
  apex := by simp [h.monic_B.normal_empty]

lemma Sound.upright (h : P.Sound n) : Upright P.m (P.north * P.east) :=
  h.upright_north.mul h.upright_east

lemma Sound.homogeneous_g (h : P.Sound n) : P.g.IsHomogeneous P.b :=
  h.homogeneous_B.homogeneous_normal _ (isHomogeneous_X _) _ (isHomogeneous_zero ..)

end Pattern

abbrev Width (ι : Type) := (ι → ℝ) × ℝ

def axis : Option ι → Width ι
 | some i => (Regalia.kronecker i, 0)
 | none => (0, 1)

variable [Finite ι]

/-- The linear polynomial on the horizontal plane. -/
def leaf : (ι → ℝ) →ₗ[ℝ] Leaf ι :=
  letI := Fintype.ofFinite ι
  { toFun := fun x => ∑ i, x i • X i
    map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_smul, Finset.smul_sum] }

/-- The linear polynomial, also including the last variable. -/
def line : Width ι →ₗ[ℝ] Plane ι where
  toFun v := place (leaf v.1) + v.2 • ver
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [mul_smul]

section
variable {κ : Type} [Fintype κ]

lemma leaf_apply (x : κ → ℝ) : leaf x = ∑ i, x i • X i := by
  simp only [leaf, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show Fintype.ofFinite κ = ‹Fintype κ› from Subsingleton.elim ..]

lemma line_apply (v : Width κ) :
    line v = ∑ i, v.1 i • hor i + v.2 • ver := by
  simp [line, leaf_apply]

end

@[simp] lemma line_hor (x : ι → ℝ) : line (x, 0) = place (leaf x) := by simp [line]
@[simp] lemma line_ver (s : ℝ) : line ((0, s) : Width ι) = s • ver := by simp [line]

lemma leaf_kron (i : ι) : leaf (Regalia.kronecker i) = X i := by
  let := Fintype.ofFinite ι
  classical
  simp [leaf_apply, Regalia.kronecker]

lemma line_axis (i : Option ι) : line (axis i) = X i := by
  cases i <;> simp [axis, leaf_kron, hor, ver]

lemma line_onto (i : Option ι) : X i ∈ Set.range line := ⟨_, line_axis i⟩

lemma homogeneous_leaf (x : ι → ℝ) : (leaf x).IsHomogeneous 1 := by
  let := Fintype.ofFinite ι
  rw [← mem_homogeneousSubmodule, leaf_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ (x i) (isHomogeneous_X _ i)

lemma homogeneous_line (v : Width ι) : (line v).IsHomogeneous 1 :=
  (homogeneous_place (homogeneous_leaf _)).add
    ((homogeneousSubmodule _ _ _).smul_mem _ homogeneous_ver)

lemma homogeneous_lines (ls : List (Width ι)) :
    (ls.map line).prod.IsHomogeneous ls.length := by
  simpa using homogeneous_list (ls.map line) (by
    simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact homogeneous_line _)

@[elab_as_elim] lemma axis_induction {P : Width ι → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (s : ℝ) x, P x → P (s • x))
    (unit : ∀ i, P (axis i)) (v : Width ι) : P v := by
  let := Fintype.ofFinite ι
  classical
  have : v = ∑ i, v.1 i • axis (some i) + v.2 • axis none := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, axis, Regalia.kronecker]
  rw [this]
  exact add _ _
    (Finset.sum_induction _ P add zero (fun _ _ => smul _ _ (unit _))) (smul _ _ (unit _))

variable {n : ℕ}

/-- Symmetric table pairing with polynomials. -/
def pair (F : StencilForm n (Width ι)) : Plane ι →ₗ[ℝ] ℝ :=
  (basisMonomials _ _).constr ℝ fun d => F.table (d.toMultiset.toList.map axis)

omit [Finite ι] in
lemma pair_axes (F : StencilForm n (Width ι)) (ls : List (Option ι)) :
    pair F (ls.map X).prod = F.table (ls.map axis) := by
  have aux : ∃ d : Option ι →₀ ℕ, d.toMultiset = ↑ls ∧
      (ls.map X).prod = (monomial d 1 : Plane ι) := by
    induction ls with
    | nil => exact ⟨0, by simp⟩
    | cons i ls ih =>
      obtain ⟨d, hd, h⟩ := ih
      refine ⟨Finsupp.single i 1 + d, by simp [hd], ?_⟩
      rw [List.map_cons, List.prod_cons, h, X, monomial_mul_monomial, one_mul]
  obtain ⟨d, hd, h⟩ := aux
  rw [h, ← show basisMonomials _ _ d = monomial d (1 : ℝ) from by simp, pair,
    Module.Basis.constr_basis]
  apply F.perm; apply List.Perm.map; exact Multiset.coe_eq_coe.mp (by simpa)

lemma pair_lines (F : StencilForm n (Width ι)) (ls : List (Width ι)) :
    pair F (ls.map line).prod = F.table ls := by
  suffices ∀ ks : List (Option ι), pair F ((ls.map line).prod * (ks.map X).prod) =
      F.table (ls ++ ks.map axis) by simpa using this []
  induction ls with
  | nil =>
    intro ks; simpa using pair_axes F ks
  | cons x ls ih =>
    intro ks
    rw [List.map_cons, List.prod_cons, List.cons_append, mul_assoc]
    refine axis_induction ?_ ?_ ?_ ?_ x
    · simp [F.zero]
    · intro x y hx hy; simp [F.add, add_mul, hx, hy]
    · intro s x hx; simp [F.smul, hx]
    · intro i
      rw [line_axis, mul_left_comm, ← F.move]
      exact ih (i :: ks)

omit [Finite ι] in
lemma pair_vanish (F : StencilForm n (Width ι)) {k} {p : Plane ι}
    (hp : IsHomogeneous p k) (h : k ≠ n) : pair F p = 0 := by
  refine list_induction hp (by simp) (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun s x _ hx => by rw [map_smul, hx, smul_zero]) ?_
  intro ls e; rw [pair_axes]; exact F.vanish (by rwa [List.length_map, e])

namespace Pattern

variable (P : Pattern ι)

/-- The marked moment cost table from the bare cost table. -/
def form (F : StencilForm n (Width ι)) : StencilForm n (Width ι) where
  table ls := if ls.length = n then pair F
    (revolve P.m P.north P.east (ls.map line).prod) else 0
  vanish h := ite_eq_right h
  perm h := by rw [h.length_eq, (h.map line).prod_eq]
  add x y ls := by simp [add_mul]; split <;> simp
  smul s x ls := by simp

variable {P}

lemma table_form (h : P.Sound n) (F : StencilForm n (Width ι)) (ls : List (Width ι)) :
    (P.form F).table ls = pair F (revolve P.m P.north P.east (ls.map line).prod) := by
  by_cases hlen : ls.length = n
  · exact ite_eq_left hlen
  · rw [(P.form F).vanish hlen]
    exact (pair_vanish F (revolve_homogeneous h.upright_north h.upright_east
      (homogeneous_lines ls)) hlen).symm

lemma pair_form (h : P.Sound n) (F : StencilForm n (Width ι)) (p : Plane ι) :
    pair (P.form F) p = pair F (revolve P.m P.north P.east p) := by
  suffices ∀ ks : List (Option ι), pair (P.form F) (p * (ks.map X).prod) =
      pair F (revolve P.m P.north P.east (p * (ks.map X).prod)) by simpa using this []
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro ks
    rw [C_mul', map_smul, map_smul, map_smul, pair_axes, table_form h]
    simp [List.map_map, Function.comp_def, line_axis]
  | add _ _ ih jh => intro ks; simp [add_mul, ih, jh]
  | mul_X p i ih => intro ks; rw [mul_assoc]; exact ih (i :: ks)

end Pattern
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
