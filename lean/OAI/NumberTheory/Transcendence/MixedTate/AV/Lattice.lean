module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LatticeQ
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Exponential lattices

* Integral vs rational
* Compactness implies full rank
* Existence of markings
* Functoriality and clearing denominators
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open Module

namespace OAI.NumberTheory.Transcendence.AGp

variable {S T : Scheme.{0}} {G H : AGp S} {J : AGp T} {s : S.pt ℂ} {t : T.pt ℂ}
variable {n : Type*}

/-- Inclusion of the lattice into the rational lattice. -/
def incQ (G : AGp S) (s : S.pt ℂ) : G.lattice s →ₗ[ℤ] G.latticeQ s :=
  (G.lattice s).subtype.codRestrict ((G.latticeQ s).restrictScalars ℤ)
    (fun x => lattice_le_latticeQ x.property)

@[simp] lemma incQ_val (x : G.lattice s) : (G.incQ s x).val = x.val := rfl

lemma incQ_injective : Function.Injective (G.incQ s) :=
  fun _ _ h => Subtype.ext (congrArg (Subtype.val : G.latticeQ s → _) h)

instance : IsLocalizedModule (nonZeroDivisors ℤ) (G.incQ s) where
  map_units x := by
    rw [← (Algebra.lsmul ℤ ℤ (G.latticeQ s) (A := ℚ)).commutes]
    exact (IsLocalization.map_units ℚ x).map _
  surj x := by
    obtain ⟨m,hm,h⟩ := mem_latticeQ.mp x.property
    refine ⟨(⟨_,h⟩, ⟨m, mem_nonZeroDivisors_of_ne_zero (by positivity)⟩), ?_⟩
    apply Subtype.ext
    exact Nat.cast_smul_eq_nsmul ℤ m x.val
  exists_of_eq e := ⟨1, by simp [incQ_injective e]⟩

lemma incQ_baseChange (G : AGp S) (s : S.pt ℂ) : IsBaseChange ℚ (G.incQ s) :=
  IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ) ℚ _

lemma finrank_latticeQ : finrank ℚ (G.latticeQ s) = finrank ℤ (G.lattice s) :=
  (G.incQ_baseChange s).finrank_eq

def latticeBasisQ (b : Basis n ℤ (G.lattice s)) : Basis n ℚ (G.latticeQ s) :=
  (b.baseChange ℚ).map (G.incQ_baseChange s).equiv

@[simp] lemma latticeBasisQ_apply (b : Basis n ℤ (G.lattice s)) (i : n) :
    latticeBasisQ b i = G.incQ s (b i) := by
  simp [latticeBasisQ]

section Rank

variable [ExpTheory]

instance : Module.Finite ℚ (G.latticeQ s) :=
  Module.Finite.equiv (G.incQ_baseChange s).equiv

lemma finrank_lattice :
    finrank ℤ (G.lattice s) = finrank ℝ (Submodule.span ℝ (G.lattice s : Set (G.Lie s))) := by
  have h : DiscreteTopology (Submodule.span ℤ (G.lattice s : Set (G.Lie s))) := by
    rw [Submodule.span_eq]; infer_instance
  have e : finrank ℤ (Submodule.span ℤ (G.lattice s : Set (G.Lie s))) = _ :=
    (Real.finrank_eq_int_finrank_of_discrete h).symm
  rw [Submodule.span_eq] at e
  exact e

lemma finrank_lattice_le : finrank ℤ (G.lattice s) ≤ 2 * finrank ℂ (G.Lie s) := by
  rw [finrank_lattice, ← Complex.finrank_real_complex, Module.finrank_mul_finrank]
  exact Submodule.finrank_le _

omit [ExpTheory] in
lemma exp_eq_exp {v w : G.Lie s} :
    G.exp s v = G.exp s w ↔ v - w ∈ G.lattice s := by
  rw [mem_lattice, map_sub, sub_eq_zero]

omit [ExpTheory] in
lemma exp_add_lattice (v : G.Lie s) (w : G.lattice s) :
    G.exp s (v + w) = G.exp s v := by simp

omit [ExpTheory] in
lemma exists_comp_exp {X : Type*} (f : G.Lie s → X)
    (h : ∀ v, ∀ w : G.lattice s, f (v + w) = f v) :
    ∃ g, f = g ∘ G.exp s := by
  have hf : Function.FactorsThrough f (G.exp s) := by
    intro v v' e
    simpa using h v' ⟨_,exp_eq_exp.mp e⟩
  exact ⟨_, hf.extend_comp (fun _ => f 0) |>.symm⟩

lemma continuousAt_comp_exp_iff {X : Type*} [TopologicalSpace X] {g : G.pt s → X}
    {v : G.Lie s} :
    ContinuousAt (g ∘ G.exp s) v ↔ ContinuousAt g (G.exp s v) := by
  rw [ContinuousAt, ContinuousAt, ← (isOpenMap_exp G s).map_nhds_eq
    (continuous_exp G s).continuousAt, Filter.tendsto_map'_iff]
  rfl

lemma isCompact_periodic [CompactSpace (G.pt s)] {X : Type*} [TopologicalSpace X]
    {f : G.Lie s → X} (hf : Continuous f)
    (h : ∀ v, ∀ w : G.lattice s, f (v + w) = f v) : IsCompact (Set.range f) := by
  obtain ⟨g,rfl⟩ := exists_comp_exp f h
  rw [Set.range_comp]
  apply (isClopen_range_exp G s).isClosed.isCompact.image_of_continuousOn
  rintro _ ⟨v,rfl⟩
  exact (continuousAt_comp_exp_iff.mp hf.continuousAt).continuousWithinAt

instance [CompactSpace (G.pt s)] : IsZLattice ℝ (G.lattice s) where
  span_top := by
    by_contra h
    obtain ⟨f,hf,e⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
    apply NoncompactSpace.noncompact_univ (X := ℝ)
    rw [← Set.range_eq_univ.mpr (LinearMap.surjective_of_ne_zero hf)]
    apply isCompact_periodic f.continuous_of_finiteDimensional
    intro v w
    rw [map_add, LinearMap.mem_ker.mp (e (Submodule.subset_span w.property)), add_zero]

omit [ExpTheory] in
lemma span_basis_latticeQ (b : Basis n ℚ (G.latticeQ s)) :
    Submodule.span ℝ (Set.range fun i => (b i : G.Lie s)) =
      Submodule.span ℝ (G.lattice s : Set (G.Lie s)) := by
  change Submodule.span ℝ (Set.range ((G.latticeQ s).subtype ∘ b)) = _
  rw [← Submodule.span_span_of_tower ℚ ℝ, Set.range_comp, ← Submodule.map_span, b.span_eq,
    Submodule.map_top, Submodule.range_subtype, latticeQ, Submodule.span_span_of_tower]

lemma independent_basis_latticeQ (b : Basis n ℚ (G.latticeQ s)) :
    LinearIndependent ℝ (fun i => (b i : G.Lie s)) := by
  have := Module.Finite.finite_basis b
  let := Fintype.ofFinite n
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_basis_latticeQ,
    ← finrank_lattice, ← finrank_latticeQ, Module.finrank_eq_card_basis b]

lemma independent_basis_lattice (b : Basis n ℤ (G.lattice s)) :
    LinearIndependent ℝ (fun i => (b i : G.Lie s)) := by
  simpa using independent_basis_latticeQ (latticeBasisQ b)

namespace AbVar

variable (h : G.AbVar)
include h

lemma isZLattice (s : S.pt ℂ) : IsZLattice ℝ (G.lattice s) :=
  have := h.compact s
  inferInstance

lemma span_lattice (s : S.pt ℂ) : Submodule.span ℝ (G.lattice s : Set (G.Lie s)) = ⊤ :=
  (h.isZLattice s).span_top

lemma span_latticeQ (s : S.pt ℂ) : Submodule.span ℝ (G.latticeQ s : Set (G.Lie s)) = ⊤ := by
  rw [latticeQ, Submodule.span_span_of_tower, h.span_lattice]

lemma span_lattice_complex (s : S.pt ℂ) :
    Submodule.span ℂ (G.lattice s : Set (G.Lie s)) = ⊤ := by
  rw [← Submodule.span_span_of_tower ℝ, h.span_lattice]; simp

lemma span_latticeQ_complex (s : S.pt ℂ) :
    Submodule.span ℂ (G.latticeQ s : Set (G.Lie s)) = ⊤ := by
  rw [latticeQ, Submodule.span_span_of_tower, h.span_lattice_complex]

lemma finrank_lattice (s : S.pt ℂ) :
    finrank ℤ (G.lattice s) = 2 * finrank ℂ (G.Lie s) := by
  rw [AGp.finrank_lattice, h.span_lattice, finrank_top, ← Complex.finrank_real_complex,
    Module.finrank_mul_finrank]

lemma finrank_latticeQ (s : S.pt ℂ) :
    finrank ℚ (G.latticeQ s) = 2 * finrank ℂ (G.Lie s) :=
  AGp.finrank_latticeQ.trans (h.finrank_lattice s)

/-- Real basis from a rational basis of periods. -/
def basisReal (b : Basis n ℚ (G.latticeQ s)) : Basis n ℝ (G.Lie s) :=
  Basis.mk (independent_basis_latticeQ b) (by rw [span_basis_latticeQ, h.span_lattice])

@[simp] lemma basisReal_apply (b : Basis n ℚ (G.latticeQ s)) (i : n) :
    h.basisReal b i = b i := by simp [basisReal]

section
variable [_root_.Finite n]

/-- Marking from a rational basis. -/
def markQ (b : Basis n ℚ (G.latticeQ s)) : G.Mark s n :=
  Mark.ofBasisRat (h.basisReal b) b (by simp)

@[simp] lemma markQ_basisRat (b : Basis n ℚ (G.latticeQ s)) : (h.markQ b).basisRat = b :=
  Mark.ofBasisRat_basisRat ..

@[simp] lemma markQ_basisReal (b : Basis n ℚ (G.latticeQ s)) :
    (h.markQ b).basisReal = h.basisReal b :=
  Mark.ofBasisRat_basisReal ..

/-- Marking from an integral basis. -/
def mark (b : Basis n ℤ (G.lattice s)) : G.Mark s n :=
  Mark.ofBasisInt (h.basisReal (latticeBasisQ b)) b (by simp)

lemma mark_integral (b : Basis n ℤ (G.lattice s)) : (h.mark b).Integral :=
  Mark.ofBasisInt_integral _ _ _

@[simp] lemma mark_basisInt (b : Basis n ℤ (G.lattice s)) (hi) : (h.mark b).basisInt hi = b :=
  Mark.ofBasisInt_basisInt ..

lemma mark_eq_markQ (b : Basis n ℤ (G.lattice s)) :
    h.mark b = h.markQ (latticeBasisQ b) :=
  Mark.ext rfl

@[simp] lemma mark_basisRat (b : Basis n ℤ (G.lattice s)) :
    (h.mark b).basisRat = latticeBasisQ b := by rw [mark_eq_markQ, markQ_basisRat]

@[simp] lemma mark_basisReal (b : Basis n ℤ (G.lattice s)) :
    (h.mark b).basisReal = h.basisReal (latticeBasisQ b) := by rw [mark_eq_markQ, markQ_basisReal]

end

lemma exists_mark (s : S.pt ℂ) :
    ∃ m : G.Mark s (Fin (2 * finrank ℂ (G.Lie s))), m.Integral :=
  ⟨_, h.mark_integral (Module.finBasisOfFinrankEq _ _ (h.finrank_lattice s))⟩

end AbVar

variable {k : Type} [Field k] {A : AGp (Sp k)}

lemma AbVar.finrank_lattice_dim (h : A.AbVar) (q : (Sp k).pt ℂ) :
    finrank ℤ (A.lattice q) = 2 * A.dim := by rw [h.finrank_lattice, finrank_lie_eq]

lemma AbVar.finrank_latticeQ_dim (h : A.AbVar) (q : (Sp k).pt ℂ) :
    finrank ℚ (A.latticeQ q) = 2 * A.dim := by rw [h.finrank_latticeQ, finrank_lie_eq]

lemma AbVar.exists_mark_dim (h : A.AbVar) (q : (Sp k).pt ℂ) :
    ∃ m : A.Mark q (Fin (2 * A.dim)), m.Integral := by
  rw [← A.finrank_lie_eq q]; exact h.exists_mark q

end Rank

/-! ### Lattice maps -/

section
variable {F : Type*} [FunLike F (G.Lie s) (J.Lie t)] [AddMonoidHomClass F (G.Lie s) (J.Lie t)]
  {f : F}

lemma maps_latticeQ (h : ∀ v ∈ G.lattice s, f v ∈ J.lattice t) :
    ∀ v ∈ G.latticeQ s, f v ∈ J.latticeQ t := by
  intro v hv
  obtain ⟨m,hm,hv⟩ := mem_latticeQ.mp hv
  exact mem_latticeQ.mpr ⟨m,hm,by rw [← map_nsmul]; exact h _ hv⟩

lemma mem_latticeQ_iff_of_lattice (h : ∀ v, f v ∈ J.lattice t ↔ v ∈ G.lattice s) (v) :
    f v ∈ J.latticeQ t ↔ v ∈ G.latticeQ s := by
  simp only [mem_latticeQ, ← map_nsmul, h]

lemma exists_nsmul_maps_lattice [ExpTheory]
    (h : ∀ v ∈ G.latticeQ s, f v ∈ J.latticeQ t) :
    ∃ m : ℕ, 0 < m ∧ ∀ v ∈ G.lattice s, m • f v ∈ J.lattice t := by
  obtain ⟨r,hr⟩ := Module.Finite.fg_top (R := ℤ) (M := G.lattice s)
  have h' (v : r) := mem_latticeQ.mp (h v.val.val (lattice_le_latticeQ v.val.property))
  choose a ha he using h'
  classical
  let m := ∏ v : r, a v
  refine ⟨m, Finset.prod_pos (fun v _ => ha v), fun v hv => ?_⟩
  let l : G.lattice s →ₗ[ℤ] J.Lie t :=
    m • (((f : G.Lie s →+ J.Lie t).toIntLinearMap).comp (G.lattice s).subtype)
  suffices ⊤ ≤ (J.lattice t).comap l from this (show (⟨v,hv⟩ : G.lattice s) ∈ (⊤ : Submodule ℤ _) from trivial)
  rw [← hr, Submodule.span_le]
  intro v hv
  change m • f v ∈ J.lattice t
  obtain ⟨b,e⟩ : a ⟨v,hv⟩ ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  rw [e, mul_comm, mul_smul]
  exact nsmul_mem (he ⟨v,hv⟩) b

end

variable [ExpTheory]

lemma d_lattice (f : G ⟶ H) : ∀ v ∈ G.lattice s, f.d s v ∈ H.lattice s := by
  intro v hv
  rw [mem_lattice, ← pt_exp, mem_lattice.mp hv, map_zero]

lemma d_latticeQ (f : G ⟶ H) : ∀ v ∈ G.latticeQ s, f.d s v ∈ H.latticeQ s :=
  maps_latticeQ (d_lattice _)

def Hom.dZ (f : G ⟶ H) (s : S.pt ℂ) : G.lattice s →ₗ[ℤ] H.lattice s :=
  ((f.d s).restrictScalars ℤ).restrict (d_lattice _)

def Hom.dQ (f : G ⟶ H) (s : S.pt ℂ) : G.latticeQ s →ₗ[ℚ] H.latticeQ s :=
  ((f.d s).restrictScalars ℚ).restrict (d_latticeQ _)

@[simp] lemma dZ_val (f : G ⟶ H) (v : G.lattice s) :
    (f.dZ s v).val = f.d s v := rfl

@[simp] lemma dQ_val (f : G ⟶ H) (v : G.latticeQ s) :
    (f.dQ s v).val = f.d s v := rfl

@[simp] lemma dQ_incQ (f : G ⟶ H) (v : G.lattice s) :
    f.dQ s (G.incQ s v) = H.incQ s (f.dZ s v) := rfl

lemma Mark.exists_rep_d [Fintype n] {n' : Type*} (m : G.Mark s n)
    (m' : H.Mark s n') (f : G ⟶ H) : ∃ P, m.Rep m' (f.d s) P :=
  m.exists_rep m' (d_latticeQ f)

lemma d_mem_lattice_iff (f : G ⟶ H) (hf : Function.Injective (f.pt s)) (v : G.Lie s) :
    f.d s v ∈ H.lattice s ↔ v ∈ G.lattice s := by
  rw [mem_lattice, ← pt_exp, mem_lattice, map_eq_zero_iff _ hf]

lemma d_mem_latticeQ_iff (f : G ⟶ H) (hf : Function.Injective (f.pt s)) (v : G.Lie s) :
    f.d s v ∈ H.latticeQ s ↔ v ∈ G.latticeQ s :=
  mem_latticeQ_iff_of_lattice (d_mem_lattice_iff f hf) v

omit [ExpTheory] in
def restrictEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) {U : Submodule R M} {V : Submodule R N}
    (h : ∀ x, e x ∈ V ↔ x ∈ U) : U ≃ₗ[R] V :=
  e.ofSubmodules _ _ (by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [h])

namespace Cart
variable {u : S ⟶ T} (a : Cart u G J) (e : u.pt s = t)

@[simp] lemma d_mem_lattice (v : G.Lie s) :
    a.d e v ∈ J.lattice t ↔ v ∈ G.lattice s := by
  rw [mem_lattice, ← pt_exp, mem_lattice, map_eq_zero_iff _ (a.pt e).injective]

@[simp] lemma d_mem_latticeQ (v : G.Lie s) :
    a.d e v ∈ J.latticeQ t ↔ v ∈ G.latticeQ s :=
  mem_latticeQ_iff_of_lattice (a.d_mem_lattice e) v

@[simp] lemma symm_d_mem_lattice (v : J.Lie t) :
    (a.d e).symm v ∈ G.lattice s ↔ v ∈ J.lattice t := by
  rw [← a.d_mem_lattice e, LinearEquiv.apply_symm_apply]

@[simp] lemma symm_d_mem_latticeQ (v : J.Lie t) :
    (a.d e).symm v ∈ G.latticeQ s ↔ v ∈ J.latticeQ t := by
  rw [← a.d_mem_latticeQ e, LinearEquiv.apply_symm_apply]

def dZ : G.lattice s ≃ₗ[ℤ] J.lattice t :=
  restrictEquiv ((a.d e).restrictScalars ℤ) (a.d_mem_lattice e)

def dQ : G.latticeQ s ≃ₗ[ℚ] J.latticeQ t :=
  restrictEquiv ((a.d e).restrictScalars ℚ) (a.d_mem_latticeQ e)

@[simp] lemma dZ_val (x) : (a.dZ e x).val = a.d e x := rfl

@[simp] lemma dQ_val (x) : (a.dQ e x).val = a.d e x := rfl

@[simp] lemma symm_dZ_val (x) : ((a.dZ e).symm x).val = (a.d e).symm x := rfl

@[simp] lemma symm_dQ_val (x) : ((a.dQ e).symm x).val = (a.d e).symm x := rfl

end Cart

/-! ### Conjugation -/

open scoped ComplexConjugate

variable {s' : S.pt ℂ}

omit [ExpTheory] in
lemma map_conj_symm (e : s.map conj = s') : s'.map conj = s := by
  rw [← e]; simp

omit [ExpTheory] in
@[simp] lemma map_conj_conj (e : s.map conj = s') (x : G.pt s) :
    G.map conj (map_conj_symm e) (G.map conj e x) = x := by
  simp

omit [ExpTheory] in
lemma lieMap_conj_conj (e : s.map conj = s') (v : G.Lie s) :
    G.lieMap conj (map_conj_symm e) (G.lieMap conj e v) = v := by
  rw [lieMap_lieMap, lieMap_congr (h' := s.map_id) (by simp), lieMap_id]

@[simp] lemma lieMap_conj_mem_lattice (e : s.map conj = s') (v : G.Lie s) :
    G.lieMap conj e v ∈ G.lattice s' ↔ v ∈ G.lattice s := by
  rw [mem_lattice, mem_lattice, ← map_conj_exp]
  exact map_eq_zero_iff _ (Function.LeftInverse.injective (map_conj_conj e))

@[simp] lemma lieMap_conj_mem_latticeQ (e : s.map conj = s') (v : G.Lie s) :
    G.lieMap conj e v ∈ G.latticeQ s' ↔ v ∈ G.latticeQ s :=
  mem_latticeQ_iff_of_lattice (lieMap_conj_mem_lattice e) v

end OAI.NumberTheory.Transcendence.AGp
