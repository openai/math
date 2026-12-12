module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.RationalPrincipalOpen
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement.BaseChange
public import OAI.NumberTheory.Transcendence.LinearAlgebra.SpanMap
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Ranks of modules on rational principal opens

A finite module of constant fiber rank is projective. A finite set of complex
points has a common principal neighborhood on which a frame can be chosen.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.FiberRank

open TensorProduct Module
open PeriodRelations.Adelic.Surface.Supplement

variable {ι : Type} {B : RationalPrincipalOpen ι}
  {M N : Type} [AddCommGroup M] [Module B.R M] [AddCommGroup N] [Module B.R N]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable (M) in
def dimension (x : B.domain) : ℕ :=
  letI := (B.evaluate x).toAlgebra
  finrank ℂ (ℂ ⊗[B.R] M)

lemma dimension_of_isBaseChange {x : B.domain} {f : M → V} (bc : IsBC (B.evaluate x) f) :
    dimension M x = finrank ℂ V := by
  let := (B.evaluate x).toAlgebra
  exact (bc.equiv).finrank_eq

lemma span_range {x : B.domain} {f : M →ₛₗ[B.evaluate x] V} (bc : IsBC (B.evaluate x) f)
    (g : N →ₛₗ[B.evaluate x] W)
    (a : M →ₗ[B.R] N) (b : V →ₗ[ℂ] W)
    (sq : ∀ x, b (f x) = g (a x)) :
    a.range.spanMap g = b.range := by
  rw [← Submodule.map_top, Submodule.spanMap_map sq, bc.spanMap_top, Submodule.map_top]

lemma fundamental [FiniteDimensional ℂ V] {x : B.domain} {f : M →ₛₗ[B.evaluate x] V} (bc : IsBC (B.evaluate x) f)
    (S : Submodule B.R M) :
    dimension (M ⧸ S) x + finrank ℂ (S.spanMap f) = dimension M x := by
  let := (B.evaluate x).toAlgebra
  let q := (S.mkQ.baseChange ℂ).comp bc.equiv.symm.toLinearMap
  have sur : Function.Surjective q :=
    (LinearMap.baseChange_surjective _ S.mkQ_surjective).comp bc.equiv.symm.surjective
  have ker : q.ker = S.spanMap f := by
    have e : (S.baseChange ℂ).map bc.equiv.toLinearMap = S.spanMap f :=
      bc.map_baseChange _
    rw [← e]
    ext v
    change S.mkQ.lTensor ℂ (bc.equiv.symm v) = 0 ↔ _
    rw [← LinearMap.mem_ker, lTensor_mkQ, Submodule.mem_map_equiv]
    rfl
  have := q.finrank_range_add_finrank_ker
  rw [ker, LinearMap.range_eq_top.mpr sur, finrank_top] at this
  rw [dimension_of_isBaseChange bc]
  exact this

variable (B M) in
def Uniform : Prop := ∀ x y : B.domain, dimension M x = dimension M y

private lemma Uniform.constant (h : Uniform B M) : Constant B.R M := by
  intro V W _ _ _ _ σ τ f g bf bg
  rw [← B.evaluate_ofHom σ] at bf; rw [← B.evaluate_ofHom τ] at bg
  rw [← dimension_of_isBaseChange bf, ← dimension_of_isBaseChange bg, h]

variable [Fintype ι]

lemma exists_injective_evaluation (B : RationalPrincipalOpen ι) : ∃ x, Function.Injective (B.evaluate x) := by
  obtain ⟨σ,s⟩ := realize (⊥ : Ideal B.R)
  exact ⟨B.ofHom σ, by rw [B.evaluate_ofHom]; exact (RingHom.injective_iff_ker_eq_bot _).mpr s⟩

variable [Module.Finite B.R M]

lemma Uniform.flat (h : Uniform B M) : Module.Flat B.R M := h.constant.flat

lemma Uniform.projective (h : Uniform B M) : Module.Projective B.R M := by
  have := h.flat
  have := Module.finitePresentation_of_finite B.R M
  exact Module.Flat.projective_of_finitePresentation

omit [Fintype ι] in
private lemma dimension_le_of_injective_evaluation {x : B.domain} {f : M → V} (bc : IsBC (B.evaluate x) f)
    (z : B.domain) (hz : Function.Injective (B.evaluate z)) [FiniteDimensional ℂ V] :
    dimension M z ≤ dimension M x := by
  obtain ⟨a,s⟩ := lifts bc.span_range rfl
  obtain ⟨r,r0,l⟩ := spans_after bc s
  have r' : IsUnit (B.evaluate z r) :=
    isUnit_iff_ne_zero.mpr (fun e => r0 (by rw [(map_eq_zero_iff _ hz).mp e, map_zero]))
  let := (B.evaluate z).toAlgebra
  have t := l.base ((TensorProduct.isBaseChange B.R M ℂ).isBC) r'
  rw [dimension_of_isBaseChange bc]
  unfold dimension
  rw [← finrank_top, ← t]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_fin _)

omit [Fintype ι] in
lemma dimension_le_of_generic {z x : B.domain} (hz : Function.Injective (B.evaluate z)) : dimension M z ≤ dimension M x := by
  let := (B.evaluate x).toAlgebra
  exact dimension_le_of_injective_evaluation ((TensorProduct.isBaseChange B.R M ℂ).isBC) z hz

lemma uniform_pair [Module.Finite B.R N]
    (h : ∀ x y : B.domain, dimension M x + dimension N x = dimension M y + dimension N y) :
    Uniform B M ∧ Uniform B N := by
  obtain ⟨z,hz⟩ := exists_injective_evaluation B
  have aux (x : B.domain) : dimension M x = dimension M z ∧ dimension N x = dimension N z := by
    have := h x z
    have : dimension M z ≤ dimension M x := dimension_le_of_generic hz
    have : dimension N z ≤ dimension N x := dimension_le_of_generic hz
    omega
  exact ⟨fun x y => (aux x).1.trans (aux y).1.symm,fun x y => (aux x).2.trans (aux y).2.symm⟩

/-! ## Semilocal frame -/

variable {J : Type} [Finite J]

omit [Fintype ι] in
private lemma exists_outside_finite_union {X : Type} [AddCommGroup X] [Module B.R X]
    (p : J → Submodule B.R X) (hp : ∀ j, p j ≠ ⊤) :
    ∃ x, ∀ j, x ∉ p j := by
  let := Module.compHom X (algebraMap ℚ B.R)
  have : IsScalarTower ℚ B.R X := IsScalarTower.of_compHom ..
  by_contra! h
  obtain ⟨j, hj⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun j => (p j).restrictScalars ℚ)
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (h x))
  exact hp j (by ext x; exact SetLike.ext_iff.mp hj x)

omit [Fintype ι] [Module.Finite B.R M] in
private lemma exists_independent_on_finite_fibers (x : J → B.domain)
    {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)]
    {f : ∀ j, M → W j} (bc : ∀ j, IsBC (B.evaluate (x j)) (f j))
    (d : ℕ) (hd : ∀ j, d ≤ dimension M (x j)) :
    ∃ a : Fin d → M, ∀ j, LinearIndependent ℂ (f j ∘ a) := by
  induction d with
  | zero => exact ⟨Fin.elim0, fun _ => linearIndependent_empty_type⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih (fun j => (Nat.le_succ _).trans (hd j))
    let S j := Submodule.span ℂ (Set.range (f j ∘ a))
    obtain ⟨v,hv⟩ := exists_outside_finite_union (B:=B) (fun j => (S j).comap (bc j).linearMap) (by
      intro j h
      have t : S j = ⊤ := by
        apply top_unique
        rw [← (bc j).span_range, Submodule.span_le]
        rintro _ ⟨v,rfl⟩
        exact (SetLike.ext_iff.mp h v).mpr trivial
      have e : finrank ℂ (S j) = d := by
        simpa [S] using finrank_span_eq_card (ha j)
      rw [t, finrank_top, ← dimension_of_isBaseChange (bc j)] at e
      have := hd j
      omega)
    refine ⟨Fin.cons v a, fun j => ?_⟩
    rw [Fin.comp_cons,linearIndependent_finCons]
    exact ⟨ha j,hv j⟩

private lemma exists_sections_spanning_after [Nonempty J] (h : Uniform B M) (x : J → B.domain)
    {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)]
    {f : ∀ j, M → W j} (bc : ∀ j, IsBC (B.evaluate (x j)) (f j))
    {n : Type} [Fintype n] (hd : ∀ j, Fintype.card n = dimension M (x j)) :
    ∃ r : B.R, (∀ j, B.evaluate (x j) r ≠ 0) ∧ ∃ a : n → M, After a r := by
  obtain ⟨b,hb⟩ := exists_independent_on_finite_fibers x bc (Fintype.card n) (fun j => (hd j).le)
  let a := b ∘ (Fintype.equivFin n)
  have fr (j) : Fintype.card n = finrank ℂ (W j) :=
    (hd j).trans (dimension_of_isBaseChange (bc j))
  choose r hr ha using fun j =>
    h.constant.after (bc j) (z := a) (by
      have l : LinearIndependent ℂ (f j ∘ a) := (hb j).comp _ (Fintype.equivFin n).injective
      exact Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card l).trans (fr j))) (fr j)
  let I : Submodule B.R B.R := {
    carrier := {r | SpansAfter a r}
    zero_mem' := by intro; rw [zero_smul]; exact Submodule.zero_mem _
    add_mem' := by intro _ _ h k v; rw [add_smul]; exact Submodule.add_mem _ (h v) (k v)
    smul_mem' := by intro _ _ h v; rw [smul_assoc]; exact Submodule.smul_mem _ _ (h v) }

  obtain ⟨s,hs⟩ := exists_outside_finite_union (fun j => Submodule.comap I.subtype (RingHom.ker (B.evaluate (x j)))) (by
    intro j h
    apply hr j
    exact (SetLike.ext_iff.mp h (⟨_,(ha j).span⟩ : I)).mpr trivial)
  exact ⟨s,fun j => hs j,a,⟨s.property,(ha (Classical.arbitrary J)).li⟩⟩

lemma sections_basis_on_finite_fibers [Nonempty J] (h : Uniform B M) (x : J → B.domain)
    {W : J → Type} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)]
    {f : ∀ j, M → W j} (bc : ∀ j, IsBC (B.evaluate (x j)) (f j))
    {n : Type} [Fintype n] (hd : ∀ j, Fintype.card n = dimension M (x j)) :
    ∃ r : B.R, (∀ j, B.evaluate (x j) r ≠ 0) ∧ ∃ a : n → M,
      ∀ {T V : Type} [CommRing T] [AddCommGroup V] [Module T V]
        {σ : B.R →+* T} {g : M → V},
        IsBC σ g → IsUnit (σ r) →
        ∃ b : Basis n T V, ∀ i, b i = g (a i) := by
  obtain ⟨r,p,a,q⟩ := exists_sections_spanning_after h x bc hd
  refine ⟨r,p,a,?_⟩
  intros T V _ _ _ σ g bc u
  obtain ⟨b,e⟩ := q.base bc u
  exact ⟨b,fun i => (e i).symm⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.FiberRank
