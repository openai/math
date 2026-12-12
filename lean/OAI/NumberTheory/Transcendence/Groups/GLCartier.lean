module

public import OAI.NumberTheory.Transcendence.Groups.GLCompact
public import OAI.NumberTheory.Transcendence.Groups.Affine.CartierEquation
public import OAI.NumberTheory.Transcendence.Groups.RSys.Joint

/-!
# Diagram solutions over algebras

For a complex diagram, on any finite tuple a solution in an algebra
comes from a test point of the image of the complex solutions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker

variable {A : Type*} [CommRing A] [Algebra ℂ A]

section

variable {V : Type} {d : V → Type} [∀ v, DecidableEq (d v)] [∀ v, Fintype (d v)]


/-- Ideal imposing a relation. -/
def GLRel.ideal : GLRel d ℂ → Ideal (coords (∀ v, GL (d v) ℂ))
  | .fix v => intertwinerIdeal (regular_apply v) (regular_const (y := (1 : GL (d v) ℂ))) 1 1
  | .arr v w f => intertwinerIdeal (regular_apply w) (regular_apply v) f f
  | .pair v w u f => intertwinerIdeal (regular_apply u)
      (regular_glTens.comp ((regular_apply v).prodMk (regular_apply w))) f f

lemma TestPoint.gl_glTens {X : Type} [Preaffine X] {m n : Type}
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {f : X → GL m ℂ} {g : X → GL n ℂ}
    (hf : Regular f) (hg : Regular g) (p : TestPoint X A) :
    (p.map (regular_glTens.comp (hf.prodMk hg))).gl =
      glTens ((p.map hf).gl, (p.map hg).gl) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [glTens_val, kroneckerMap_apply, gl_map, gl_map, gl_map, ← map_mul]
  rfl

lemma GLRel.solves_ideal {p : TestPoint (∀ v, GL (d v) ℂ) A} {r : GLRel d ℂ} :
    p.Solves r.ideal ↔ r.Holds (algebraMap ℂ A) p.piGL := by
  cases r <;> rw [ideal, solves_intertwinerIdeal, Holds]
  case arr => rfl
  case pair => rw [TestPoint.gl_glTens]; rfl
  case fix v =>
    rw [TestPoint.map_const, TestPoint.of_one, TestPoint.gl_one]
    simp
    rfl

namespace GLDiagram

variable (D : GLDiagram d ℂ)

/-- Ideal imposing all relations. -/
def ideal : Ideal (coords (∀ v, GL (d v) ℂ)) :=
  ⨆ r, ⨆ (_ : D.required r), r.ideal

lemma solves_ideal {p : TestPoint (∀ v, GL (d v) ℂ) A} :
    p.Solves D.ideal ↔ D.Holds (algebraMap ℂ A) p.piGL := by
  simp only [ideal, TestPoint.solves_iSup, GLRel.solves_ideal, holds_iff]

lemma mulStableIdeal : MulStableIdeal D.ideal where
  mul₀ := by
    intro S _ _ x y
    simp only [solves_ideal, TestPoint.piGL_mul]
    exact Holds.mul

lemma zeroLocus_ideal : zeroLocus D.ideal = {g | D.Holds (RingHom.id ℂ) g} := by
  ext g
  rw [← TestPoint.solves_of_complex, solves_ideal]
  rfl

variable [Finite V]

lemma vanishingIdeal_holds :
    vanishingIdeal {g | D.Holds (RingHom.id ℂ) g} = D.ideal := by
  rw [← zeroLocus_ideal, D.mulStableIdeal.vanishingIdeal]

lemma holds_iff_testPoint {g : ∀ v, GL (d v) A} :
    D.Holds (algebraMap ℂ A) g ↔
      ∃ p : TestPoint {g | D.Holds (RingHom.id ℂ) g} A,
        (p.map regular_subtype_val).piGL = g := by
  obtain ⟨x, rfl⟩ := TestPoint.bijective_piGL.2 g
  rw [← solves_ideal, ← vanishingIdeal_holds, TestPoint.solves_vanishingIdeal]
  exact exists_congr fun _ => TestPoint.bijective_piGL.1.eq_iff.symm

end GLDiagram
end

namespace GLDiagram

variable {V : Type*} {d : V → Type} [∀ v, DecidableEq (d v)] [∀ v, Fintype (d v)]
variable {D : GLDiagram d ℂ} {g : ∀ v, GL (d v) A}
variable {ι : Type} [Finite ι]

theorem Holds.testPoint_image (hg : D.Holds (algebraMap ℂ A) g) (v : ι → V) :
    ∃ p : TestPoint (D.image (RingHom.id ℂ) v) A,
      (p.map regular_subtype_val).piGL = fun i => g (v i) := by
  obtain ⟨n, w, hw⟩ := D.finite_image (RingHom.id ℂ) v
  obtain ⟨p, hp⟩ := (holds_iff_testPoint _).mp (hg.reindex (Sum.elim v w))
  let f : {k | (D.reindex (Sum.elim v w)).Holds (RingHom.id ℂ) k} →
      D.image (RingHom.id ℂ) v :=
    fun x => ⟨fun i => x.val (.inl i), by
      change _ ∈ SetLike.coe _
      rw [hw]
      exact ⟨_, x.prop, rfl⟩⟩
  have hf : Regular f := regular_subtype_iff.mpr
    (regular_pi fun i => regular_subtype_val.apply (Sum.inl i))
  exact ⟨p.map hf, funext fun i => congrFun hp (.inl i)⟩

private lemma span_aux {K M X : Type} [Field K] [AddCommGroup M] [Module K M]
    {m : ι → Type} [∀ i, Finite (m i)]
    (F : ∀ i, Matrix (m i) (m i) M)
    (pt : X → M →ₗ[K] K) (he : ∀ z, (∀ x, pt x z = 0) → z = 0) (l : M →ₗ[K] K) :
    (fun i => (F i).map l) ∈
      Submodule.span K (Set.range fun x i => (F i).map (pt x)) := by
  let f : (Σ i, m i × m i) → M := fun ⟨i, j, k⟩ => F i j k
  let W := Submodule.span K (Set.range f)
  have : Module.Finite K W := Module.Finite.span_of_finite _ (Set.finite_range f)
  let e (x : X) := (pt x).comp W.subtype
  have hl : l.comp W.subtype ∈ Submodule.span K (Set.range e) := by
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker ?_
    intro z hz
    have : z = 0 := Subtype.ext (he _ ((Submodule.mem_iInf _).mp hz))
    rw [this]
    exact Submodule.zero_mem _
  let q : (W →ₗ[K] K) →ₗ[K] ∀ i, Matrix (m i) (m i) K :=
    { toFun := fun a i => of fun j k => a
        ⟨f ⟨i, j, k⟩, Submodule.subset_span ⟨⟨i, j, k⟩, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change q (l.comp W.subtype) ∈ _
  refine Submodule.mem_comap.mp ((Submodule.span_le.mpr ?_) hl)
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨x, rfl⟩

/-- Applying a linear form to the entries on a finite tuple lands in
the linear span of the image of complex solutions there. -/
theorem Holds.mem_span_image (hg : D.Holds (algebraMap ℂ A) g) (v : ι → V)
    (L : A →ₗ[ℂ] ℂ) :
    (fun i => (g (v i)).val.map L) ∈
      Submodule.span ℂ ((fun h i => (h i).val) '' SetLike.coe (D.image (RingHom.id ℂ) v)) := by
  obtain ⟨p, hp⟩ := hg.testPoint_image v
  let X := D.image (RingHom.id ℂ) v
  rw [← congrArg (fun h : ∀ i, GL (d (v i)) A => fun i => (h i).val.map L) hp]
  let F (i) : Matrix (d (v i)) (d (v i)) (coords X) :=
    of fun j k => ((regular_subtype_val.apply i).units_val.matrix_apply j k).coord
  have h := span_aux F (fun x => (point x).toLinearMap)
    (fun _ he => Subtype.ext (funext he)) (L.comp p.hom.toLinearMap)
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, rfl⟩
  exact ⟨_, x.prop, rfl⟩

end GLDiagram

end OAI.NumberTheory.Transcendence.Groups
