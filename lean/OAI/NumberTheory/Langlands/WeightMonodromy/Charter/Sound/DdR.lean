module
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Flask
public import OAI.NumberTheory.Langlands.ClosureHom.LocalLabel
public import OAI.NumberTheory.Langlands.AbsoluteIndices
public import OAI.NumberTheory.Langlands.FRep.Labels
import OAI.NumberTheory.Langlands.FRep.Admissible

/-!
# Translation lemmas for charter de Rham periods
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound

open ArithmeticGeometry.Langlands

set_option autoImplicit false

open scoped TensorProduct
open Function

attribute [local instance] scalars tower

variable {p : ℕ} [Fact p.Prime]

section

variable {G : Type} [Group G] (X Y : FRep (QpBar p) G)
variable {A B : Type} [AddCommGroup A] [Module ℚ_[p] A] [AddCommGroup B] [Module ℚ_[p] B]

variable (A) in
/-- Pass to ordinary tensor. -/
@[expose] public def pass : PT ℚ_[p] (QpBar p) X A ≃ₗ[QpBar p] T X A :=
  PT.equivTensor ..

public lemma tensor_pass (f : X →ₗ[QpBar p] Y) (g : A →ₗ[ℚ_[p]] B) (x) :
    tensor X Y f g (pass X A x) = pass Y B (PT.map f g x) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
  | tmul => simp [tensor, pass]

end

variable {F : Type} [Field F] [NumberField F] {v : FinPlace F} {s : Site v}

section

variable [PeriodRings] (b : Flask p) (c : Lift p s) (X : GaloisRep p s.K)

public lemma mem_DdR (x) :
    pass X (BdR p) x ∈ DdR b.fill c X ↔ x ∈ FRep.DdR X c.gal := by
  rw [DdR, Submodule.mem_iInf, FRep.DdR, FRep.mem_periods]
  refine forall_congr' fun g => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    tensor_pass, (pass ..).injective.eq_iff]
  rfl

public lemma deRham_iff :
    DeRham b.fill c X ↔ FRep.DRAdmissible X c.gal := by
  let S := FRep.periodSpan X (BdR.rep c.gal)
  let R := (S.restrictScalars (QpBar p)).map (pass X (BdR p)).toLinearMap
  constructor
  · intro h
    have all : ⊤ ≤ R := by
      rw [← h]
      apply Submodule.span_le.mpr
      rintro _ ⟨a, y, hy, rfl⟩
      obtain ⟨y, rfl⟩ := (pass X (BdR p)).surjective y
      have my := (mem_DdR b c X y).mp hy
      exact ⟨_, FRep.periodSpan_rmul a (FRep.mem_periodSpan my), (tensor_pass ..).symm⟩
    apply FRep.admissible_iff.mpr
    intro x
    obtain ⟨y, hy, e⟩ := show pass X (BdR p) x ∈ R from all trivial
    rwa [← (pass X (BdR p)).injective e]
  · intro h
    rw [DeRham, Submodule.eq_top_iff']
    intro y
    obtain ⟨x, rfl⟩ := (pass X (BdR p)).surjective y
    refine FRep.Admissible.induction h x ?_ ?_
    · intro a y my
      exact Submodule.subset_span
        ⟨a, _, (mem_DdR b c X y).mpr my, tensor_pass ..⟩
    · intro _ _ ih ih'; rw [map_add]; exact Submodule.add_mem _ ih ih'

lemma lattice_eq (j) : lattice b.fill j = BdR.fil p j := by
  ext
  constructor
  · rintro ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, a, rfl⟩, rfl⟩

lemma fil_pass (L : Submodule ℚ_[p] (BdR p)) (x) :
    pass X (BdR p) x ∈ LinearMap.range (tensor X X LinearMap.id L.subtype) ↔
    x ∈ LinearMap.range (PT.map LinearMap.id L.subtype) := by
  rw [LinearMap.mem_range, LinearMap.mem_range, (pass X L).surjective.exists]
  simp only [tensor_pass, EmbeddingLike.apply_eq_iff_eq]

end

variable [LocalFld s.K] (h : (resChar s.K).val = p) (q : resCard s.K = v.q)

/-- Lift through the standard p-closure. -/
public abbrev lift : Lift p s where
  bar := ((pClosure s.K p h).barEquiv (finite_pClosure s.K p h)).symm
  isometry := (pClosure s.K p h).isometry_fixedBaseEquiv (isometry_pClosure s.K p h)
  gal := pGal s.K p h
  conjugate g x := by
    let c := pClosure s.K p h
    apply c.bar.injective
    change _ = c.bar (c.galMap g _)
    rw [ClosureHom.bar_galMap, c.bar_barEquiv_symm, c.bar_barEquiv_symm]
  f := absResDegree s.K
  size := by rw [← q, resCard_eq_resChar_pow, h]

public abbrev relabel :=
  (pClosure s.K p h).labelEquiv (isometry_pClosure s.K p h)

variable [PeriodRings] (b : Flask p) (X : GaloisRep p s.K)

lemma label_pass (τ : Socket s.K p) (x) :
    (∀ a : s.K, times X (b.fill.const ((lift h q).bar (algebraMap _ _ a))) (pass X (BdR p) x)
      = τ.val a • pass X (BdR p) x) ↔
    x ∈ PT.fiber ℚ_[p] (QpBar p) X (fun y : fixedBase (pGal s.K p h) =>
      algebraMap (QpBar p) (BdR p) y) (relabel h τ) := by
  let c := pClosure s.K p h
  let e := c.fixedBaseEquiv (isometry_pClosure s.K p h)
  change _ ↔ ∀ y, _
  rw [e.surjective.forall]
  refine forall_congr' fun a => ?_
  have er : relabel h τ (e a) = τ.val a :=
    c.labelEquiv_fixedBaseEquiv (isometry_pClosure s.K p h) τ a
  rw [er, times, tensor_pass, ← map_smul, (pass ..).injective.eq_iff]
  rfl

public abbrev restrict {R M N : Type} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] {P : Submodule R M} {Q : Submodule R N}
    (e : M ≃ₗ[R] N) (h : ∀ x, e x ∈ Q ↔ x ∈ P) : P ≃ₗ[R] Q :=
  LinearEquiv.ofEq _ _ (Submodule.ext fun x => (h x).symm) ≪≫ₗ e.ofSubmodule' Q

public lemma step_dim (τ : Socket s.K p) (j) :
    Module.finrank (QpBar p) (step b.fill (lift h q) X τ j) =
      FRep.dimDdRFil X (pGal s.K p h) (relabel h τ) j := by
  rw [FRep.dimDdRFil]
  symm
  refine LinearEquiv.finrank_eq (restrict (pass X (BdR p)) fun x => ?_)
  simp only [step, FRep.DdRFiber, FRep.DdRFil, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  rw [mem_DdR b, lattice_eq b, fil_pass, label_pass h q b]
  exact ⟨fun ⟨⟨d, f⟩, t⟩ => ⟨⟨d, t⟩, d, f⟩, fun ⟨⟨_, t⟩, d, f⟩ => ⟨⟨d, f⟩, t⟩⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Sound
