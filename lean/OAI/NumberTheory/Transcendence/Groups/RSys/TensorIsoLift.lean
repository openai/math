module

public import OAI.NumberTheory.Transcendence.Groups.RSys.TensorIsoEval

/-!
# Descent of a tensor isomorphism from its value on a generator

Suppose we are given tensor isomorphisms over S, indexed by a separating
family of maps R → S, and a common lift over R for the matrix at the
generator. We lift the entire tensor isomorphism. In Tannaka identification,
we use this to lift to a coordinate ring from its complex points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {D F : Type} [Field D] [Algebra D ℂ] [Field F] [Algebra F ℂ]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {R : Type*} {S : Type*} [CommRing R] [CommRing S]

namespace Coordinates

variable (c : Coordinates K I F) (R) [Algebra F R]
variable {X : RSys K I n} {Y : RSys K I m}

lemma read_leftInverse {i} (hi : X.IsHom Y i) (hi' : Function.Injective i.mulVec) :
    ∃ j : Matrix n m R, j * c.read R X Y i = 1 := by
  obtain ⟨j, -, hj⟩ := (c.rat_dR hi).exists_leftInverse ((minj_dR ..).mpr hi')
  exact ⟨matOver F R j, by
    rw [read, ← matOver_mul' F R (c.rat_dR hi), hj, matOver_one]⟩

lemma read_rightInverse {i} (hi : X.IsHom Y i) (hi' : Function.Surjective i.mulVec) :
    ∃ j : Matrix n m R, c.read R X Y i * j = 1 :=
  mulVec_surjective_iff_exists_right_inverse.mp (c.read_msurj R hi hi')

end Coordinates

namespace Pred.TensorIso

variable [Algebra D R] [Algebra F R] [Algebra D S] [Algebra F S]
  [Algebra D F] [IsScalarTower D F R] [IsScalarTower D F S]
variable {d : Coordinates K I D} {c : Coordinates K I F}
variable {p : Pred K I} {X : RSys K I n} {Y : RSys K I m}
variable {ι : Type*} (φ : ι → R →ₐ[F] S)

local notation:max "glmap " f:max => GeneralLinearGroup.map (AlgHom.toRingHom f)

section
variable (τ : ι → p.TensorIso d c S)

lemma liftMatrix_mono {hx : p X} {hy : p Y}
    {i} (hi : X.IsHom Y i) (hi' : Function.Injective i.mulVec)
    (hY : ∃ B, ∀ a, Matrix.map B (φ a) = ((τ a).atObj Y hy).val) :
    ∃ A, ∀ a, Matrix.map A (φ a) = ((τ a).atObj X hx).val := by
  obtain ⟨B, hB⟩ := hY
  obtain ⟨j, hj⟩ := c.read_leftInverse R hi hi'
  refine ⟨j * (B * d.read R X Y i), fun a => ?_⟩
  have e : (d.read R X Y i).map (φ a) = d.read S X Y i :=
    d.map_read R X Y i ((φ a).restrictScalars D)
  rw [Matrix.map_mul, Matrix.map_mul, e, hB, ← (τ a).natural hi hx hy]
  rw [← Matrix.mul_assoc, ← c.map_read R X Y i (φ a), ← Matrix.map_mul, hj]
  simp

lemma liftMatrix_epi {hx : p X} {hy : p Y}
    {i} (hi : X.IsHom Y i) (hi' : Function.Surjective i.mulVec)
    (hX : ∃ A, ∀ a, Matrix.map A (φ a) = ((τ a).atObj X hx).val) :
    ∃ B, ∀ a, Matrix.map B (φ a) = ((τ a).atObj Y hy).val := by
  obtain ⟨A, hA⟩ := hX
  obtain ⟨j, hj⟩ := d.read_rightInverse R hi hi'
  refine ⟨c.read R X Y i * A * j, fun a => ?_⟩
  have e : (d.read R X Y i).map (φ a) = d.read S X Y i :=
    d.map_read R X Y i ((φ a).restrictScalars D)
  rw [Matrix.map_mul, Matrix.map_mul, c.map_read, hA, (τ a).natural hi hx hy,
    Matrix.mul_assoc, ← e, ← Matrix.map_mul, hj]
  simp

end

variable (hφ : ∀ {r s}, (∀ a, φ a r = φ a s) → r = s)

include hφ

omit [Algebra F ℂ] [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
private lemma matrixExt {A B : Matrix m n R} (h : ∀ a, A.map (φ a) = B.map (φ a)) :
    A = B :=
  Matrix.ext fun i j => hφ fun a => congrArg (fun z : Matrix m n S => z i j) (h a)

omit [Algebra F ℂ] in
private lemma glExt {g g' : GL n R}
    (h : ∀ a, glmap (φ a) g = glmap (φ a) g') : g = g' :=
  Units.ext (matrixExt φ hφ (fun a => congrArg Units.val (h a)))

lemma exists_lift_of_matrix (hp : p.TensorClosed) (τ : ι → p.TensorIso d c S)
    (h : ∀ {n : Type} [DecidableEq n] [Fintype n] (Z : RSys K I n) hz,
      ∃ A, ∀ a, Matrix.map A (φ a) = ((τ a).atObj Z hz).val) :
    ∃ σ : p.TensorIso d c R, ∀ a, σ.post (φ a) = τ a := by
  have hl {n : Type} [DecidableEq n] [Fintype n] (Z : RSys K I n) (hz : p Z) :
      ∃ g : GL n R, ∀ a, glmap (φ a) g = (τ a).atObj Z hz := by
    obtain ⟨A,hA⟩ := h Z hz
    obtain ⟨B,hB⟩ := h Z.dual (hp.dual hz)
    have hi (a) : Bᵀ.map (φ a) = ((τ a).atObj Z hz)⁻¹.val := by
      rw [transpose_map, hB, (τ a).atObj_dual hp hz, glDual_val, transpose_transpose]
    refine ⟨⟨A, Bᵀ, ?_, ?_⟩, fun a => Units.ext (hA a)⟩
    · refine matrixExt φ hφ (fun a => ?_)
      rw [Matrix.map_mul, hA, hi, Units.mul_inv]
      simp
    · refine matrixExt φ hφ (fun a => ?_)
      rw [Matrix.map_mul, hA, hi, Units.inv_mul]
      simp
  choose g hg using @hl
  refine ⟨⟨g, ?_, ?_, ?_⟩, fun a => ext fun Z hz => hg Z hz a⟩
  · intro hu
    refine glExt φ hφ fun a => ?_
    rw [hg, (τ a).unit, map_one]
  · intro n m _ _ _ _ X Y hx hy hxy
    refine glExt φ hφ fun a => ?_
    rw [map_glTens, hg, hg, hg]
    exact (τ a).tens X Y hx hy hxy
  · intro n m _ _ _ _ X Y f hf hx hy
    refine matrixExt φ hφ fun a => ?_
    have e : (d.read R X Y f).map (φ a) = d.read S X Y f :=
      d.map_read R X Y f ((φ a).restrictScalars D)
    have e₁ : (g X hx).val.map (φ a) = _ := congrArg Units.val (hg X hx a)
    have e₂ : (g Y hy).val.map (φ a) = _ := congrArg Units.val (hg Y hy a)
    rw [Matrix.map_mul, Matrix.map_mul, c.map_read, e, e₁, e₂]
    exact (τ a).natural hf hx hy

/-- Membership in the evaluation image can be tested after specialization. -/
lemma mem_range_evalGenerator_of_forall (g : GL n R)
    (h : ∀ a, glmap (φ a) g ∈
      Set.range (evalGenerator (X := X) (d := d) (c := c))) :
    g ∈ Set.range (evalGenerator (X := X) (d := d) (c := c)) := by
  choose τ hτ using h
  obtain ⟨σ, hσ⟩ := exists_lift_of_matrix φ hφ X.tensorClosed_principal τ (by
    intro m _ _ Z hz
    obtain ⟨e, u, W, i, j, hi, hi', hj, hj'⟩ := hz
    have he := X.eval_generatedBy e
    have hw := he.subquotient (.of_mono hi hi')
    apply liftMatrix_epi φ τ (hx := hw) hj hj'
    apply liftMatrix_mono φ τ (hy := he) hi hi'
    refine ⟨(e.eval g).val, fun a => ?_⟩
    change (glmap (φ a) (e.eval g)).val = _
    rw [e.map_eval, ← hτ, (τ a).atObj_eval X.tensorClosed_principal X.principal_self]
    rfl)
  refine ⟨σ, glExt φ hφ fun a => ?_⟩
  rw [← hτ, ← hσ]
  rfl

end Pred.TensorIso
end OAI.NumberTheory.Transcendence.Groups.RSys
